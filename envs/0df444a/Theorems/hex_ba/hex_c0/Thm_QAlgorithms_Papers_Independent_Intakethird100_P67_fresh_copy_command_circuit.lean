-- Prove2me | Theorems.hex_ba.hex_c0.Thm_QAlgorithms_Papers_Independent_Intakethird100_P67_fresh_copy_command_circuit
-- name    : QAlgorithms.Papers.Independent.Intakethird100.P67.fresh_copy_command_circuit
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T17:35:51.884672+00:00
-- url     : https://prove2.me/theorems/bac01823-03ba-52cf-8fb5-d9c7178c9d06
-- title:
--   Implementing a list of sample-controlled commands with fresh copies and an anchor register
-- statement:
--   Given a system of $n$ qubits, an anchor, $T$ work bits and $m\ge1$, implement any finite list of the following commands on a sample circuit independent of the sample vectors, unknown unitary and input density.
--
--   * A tuple $(i,b,l,t)$ selects work bit $i$, sample $l$ on the input or output side according to $b$, and an optional Hadamard on $i$ according to $t$.
--   * An empty option disables the control and exchanges the system with the output anchor at the end of the block.
--
--   Use $L+1$ sample copies for $L=m$ times the list length, preparation of at most $T+1$ instructions and at most five instructions per pulse. Instructions are elementary gates or rotations about the product of a helper flip and a controlled register swap. For $n=0$ the physical list is empty.
--
--   The logical work coordinates consist of the minus history and the output anchor. A command uses $m$ successive fresh references. Each pulse inserts the selected normalized vector and applies $\cos(\pi/m)I+i\sin(\pi/m)W$ for the controlled register exchange $W$. The last pulse also negates the inactive sector before applying the command's final operation. Write $J_i$ for this logical step. The disabled command can use any normalized reference.
--
--   For each string $d$ of spent reference indices, give an embedding map $E_i(d)$ into the physical wires. Preparation must give the initial logical density embedded by $E_0$, and physical step $G_i$ must satisfy
--   $$G_i E_i(d)=\sum_b E_{i+1}(b,d)\langle b|_{\rm ref}J_i.$$
--   In coordinates splitting off the system ports the final maps must equal $I\otimes R_d$ where $R_a^\dagger R_b=\delta_{ab} I$.
-- source:
--   https://arxiv.org/pdf/1606.02734v2, pp. 3–4, Eqs. (9)–(11), pp. 13–15, Fig. 5 and pp. 19–21, Appendix C, Eqs. (C5)–(C11). Derived local circuit implementation lemma abstracting the command order. The preparation and instruction budgets are explicit sufficient bounds.

import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67

noncomputable section

open scoped Kronecker ComplexConjugate Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

open MeasureTheory Filter

namespace QAlgorithms.Papers.Independent.Intakethird100.P67

variable {I J K L A : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]

theorem fresh_copy_command_circuit :
    ∃ F : ∀ (n k : ℕ), Fin k → (T m : ℕ) →
      List (Option (Fin T × Bool × Fin k × Bool)) → SampleCircuit n (Fin k),
    ∀ (n k : ℕ) (a : Fin k) (T m : ℕ), 1 ≤ m →
    ∀ cmds : List (Option (Fin T × Bool × Fin k × Bool)),
      let cmd := fun j : ℕ => cmds[j]?.getD none
      let L := cmds.length*m
      let C := F n k a T m cmds
      let Op := ℕ × Matrix (Qubits C.N) (Qubits C.N) ℂ
      ∃ (start : List Op) (steps : ℕ → List Op),
      let plan := start ++ (List.range L).flatMap steps
      (∀ g ∈ plan,
        (g.1 = 1 ∧ ∃ e : ElementaryGate C.N, g.2 = elementaryMatrix e) ∨
        (g.1 = 2*n+1 ∧ ∃ (θ : ℝ) (w : (Bool ⊕ (Fin n × Bool)) ↪ Fin C.N)
          (p : Qubits C.N → Qubits C.N),
          (∀ y, p y (w (.inl false)) = !(y (w (.inl false))) ∧
            p y (w (.inl true)) = y (w (.inl true)) ∧
            (∀ i b, p y (w (.inr (i,b))) = if y (w (.inl true)) then
              y (w (.inr (i,!b))) else y (w (.inr (i,b)))) ∧
            (∀ q, q ∉ Set.range w → p y q = y q)) ∧
          g.2 = (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) •
            Matrix.of (fun x y => if x = p y then 1 else 0))) ∧
      C.copies = L+1 ∧ start.length ≤ T+1 ∧ (∀ i < L, (steps i).length ≤ 5) ∧
      (n = 0 → plan = []) ∧
      let prep := (start.map Prod.snd).foldl (fun V g => g * V) 1
      let G := fun i => ((steps i).map Prod.snd).foldl (fun V g => g * V) 1
      ∀ (phi : Fin k → EuclideanSpace ℂ (Qubits n)), (∀ j, IsState (phi j)) →
      ∀ U : Matrix.unitaryGroup (Qubits n) ℂ,
      let u := (U : Matrix (Qubits n) (Qubits n) ℂ)
      ∃ r : ℕ,
      let D := Qubits n × Qubits r
      ∃ (σ : Matrix (Qubits r) (Qubits r) ℂ)
        (post : ℕ → Matrix D D ℂ)
        (c : ℕ → Qubits r → Bool) (v : ℕ → EuclideanSpace ℂ (Qubits n)),
      let θ := Real.pi / m
      let F0 := fun j => Matrix.diagonal (fun x : D => if c j x.2 then (1 : ℂ) else -1)
      let Swap := fun j => Matrix.of fun x y : D × Qubits n =>
        if x = (if c j y.1.2 then ((y.2,y.1.2),y.1.1) else y) then (1 : ℂ) else 0
      let Ins := fun j => Matrix.of fun (x : D × Qubits n) (y : D) =>
        if x.1 = y then v j x.2 else 0
      let B0 := fun i : ℕ => if i % m + 1 = m then post (i/m) * F0 (i/m) else 1
      let J := fun i => (((B0 i) ⊗ₖ (1 : Matrix (Qubits n) (Qubits n) ℂ)) *
        ((Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • Swap (i/m))) * Ins (i/m)
      IsDensityMatrix σ ∧
      (∀ j, post j ∈ unitary _ ∧ IsState (v j)) ∧
      ∃ (w : Qubits T × Qubits n ≃ Qubits r)
        (E : (i : ℕ) → (Fin i → Qubits n) → Matrix (Qubits C.N) D ℂ)
        (s : ℕ) (e : Qubits n × Qubits s ≃ Qubits C.N)
        (R : (Fin L → Qubits n) → Matrix (Qubits s) (Qubits r) ℂ),
      let p := fun l => C.ports (.inl l)
      let f := fun x : (Qubits n × Qubits T) × Qubits n => (x.1.1,w (x.1.2,x.2))
      let flip := fun x : (Qubits n × Qubits T) × Qubits n => ((x.2,x.1.2),x.1.1)
      let Id := (1 : Matrix (Qubits n) (Qubits n) ℂ)
      σ.submatrix w w = pureDensity (minusRegister T) ⊗ₖ pureDensity (act u (phi a)) ∧
      (∀ j, match cmd j with
        | none => (∀ y, c j y = false) ∧
            (post j).submatrix f f = (1 : Matrix ((Qubits n × Qubits T) × Qubits n)
              ((Qubits n × Qubits T) × Qubits n) ℂ).submatrix flip id
        | some (i,b,l,t) =>
            (∀ x y, c j (w (x,y)) = x i) ∧
            v j = (if b then act u (phi l) else phi l) ∧
            (post j).submatrix f f = (if t then
              onAncilla (Id ⊗ₖ QAlgorithms.hadamard) i ⊗ₖ Id else 1)) ∧
      (∀ rho : Matrix (Qubits n) (Qubits n) ℂ, IsDensityMatrix rho →
        densityConjugation prep (C.initial (inputOutputRecords phi u) rho) =
          E 0 default * (rho ⊗ₖ σ) * (E 0 default)ᴴ) ∧
      (∀ i < L, ∀ d, G i * E i d =
        ∑ b : Qubits n, E (i+1) (Fin.cons b d) * (J i).submatrix (fun x => (x,b)) id) ∧
      (∀ x a l, e (x,a) (p l) = x l) ∧
      (∀ x y a b, (∀ q, q ∉ Set.range p → e (x,a) q = e (y,b) q) ↔ a=b) ∧
      (∀ a b, (R a)ᴴ * R b = if a = b then 1 else 0) ∧
      (∀ d x, (E L d).submatrix (fun a => e (x,a)) id =
        R d * (1 : Matrix D D ℂ).submatrix (fun b => (x,b)) id) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P67

end
