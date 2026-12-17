-- Prove2me | Theorems.hex_da.hex_84.Thm_QAlgorithms_Papers_Independent_Intakethird100_P67_local_history_wiring
-- name    : QAlgorithms.Papers.Independent.Intakethird100.P67.local_history_wiring
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T05:56:17.91554+00:00
-- url     : https://prove2.me/theorems/da847835-80f2-5764-b3da-7bb3df358fc6
-- title:
--   Local wiring of the fresh references and ordered ideal gates in an emulator history
-- statement:
--   For $n$ system qubits, $k\ge2$ labels, an anchor, a fixed $T$-round history and $m\ge1$, put $L=(4T+1)m$. There exists a sample layout and a program with at most $BL$ independent labeled copies and total weight at most $BnL$ for an absolute $B>0$. Elementary gates have weight one. A rotation by $t$ about the product of a helper flip and a controlled register swap has weight $2n+1$. The program matrix factors into preparation followed by $L$ blocks $G_i$. The layout, program and factorization are independent of the samples and unknown unitary.
--
--   For each normalized sample family and unitary, the logical work register holds the minus history and output anchor. In these coordinates the initial work density is their tensor product. Each logical step couples to a fresh reference in coordinates with its initial vector first. It consists of a pulse of angle $\theta=\pi/m$ about a Hermitian involution $S_i$ with idempotent reference block $P_i$, followed by a unitary $B_i$ on system and work. Write $J_i$ for its input columns at the initial reference and $V_i=B_i[I+(e^{i\theta}-1)P_i]$. The ordered product of the $V_i$ is the forward erasure history, exchange of system and output anchor, and inverse transported history, in that order.
--
--   For each string $d$ of $i$ spent reference indices there is a map $E_i(d)$ from logical registers to physical wires. Preparation gives the initial logical density embedded by $E_0$ for every input density. The local wiring identity is
--   $$G_i E_i(d)=\sum_b E_{i+1}(b,d)\langle b|_{\rm ref} J_i.$$
--   Finally, in coordinates separating the actual system ports from all other wires, $E_L(d)=I\otimes R_d$ with $R_d^\dagger R_{d'}=\delta_{dd'} I$. The index string is a basis label for discarded registers. It requires no measurement or feedback.
-- source:
--   https://arxiv.org/pdf/1606.02734v2, Fig. 5 and pp. 13–15, 19–21, Eqs. (C5)–(C11). Derived local matrix formulation of the circuit using independent pure references, coherent storage of spent copies and a retained register for system replacement.

import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67

noncomputable section

open scoped Kronecker ComplexConjugate Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

open MeasureTheory Filter

namespace QAlgorithms.Papers.Independent.Intakethird100.P67

variable {I J K L A : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]

theorem local_history_wiring :
    ∃ (B : ℝ) (F : EmulatorFamily), 0 < B ∧
    ∀ (n k : ℕ), 2 ≤ k → ∀ (a : Fin k) (T m : ℕ), 1 ≤ m → ∀ h : Fin T → Fin k,
      let cost := B * (4 * (T : ℝ) + 1) * m
      let L := (4*T+1)*m
      let C := F n k a T m h
      ∃ plan : List (ℕ × Matrix (Qubits C.N) (Qubits C.N) ℂ),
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
      (C.copies : ℝ) ≤ cost ∧
      ((plan.map Prod.fst).sum : ℕ) ≤ cost * n ∧
      ∃ (prep : Matrix (Qubits C.N) (Qubits C.N) ℂ)
        (G : ℕ → Matrix (Qubits C.N) (Qubits C.N) ℂ),
      (plan.map Prod.snd).foldl (fun V g => g * V) 1 =
        (List.range L).foldl (fun V i => G i * V) 1 * prep ∧
      ∀ (phi : Fin k → EuclideanSpace ℂ (Qubits n)), (∀ j, IsState (phi j)) →
      ∀ U : Matrix.unitaryGroup (Qubits n) ℂ,
      let u := (U : Matrix (Qubits n) (Qubits n) ℂ)
      let W := erasureGate phi a
      ∃ r : ℕ,
      let D := Qubits n × Qubits r
      ∃ (σ : Matrix (Qubits r) (Qubits r) ℂ)
        (B' : ℕ → Matrix D D ℂ)
        (S : ℕ → Matrix (D × Qubits n) (D × Qubits n) ℂ),
      let z : D → D × Qubits n := fun x => (x,fun _ => false)
      let P := fun i => (S i).submatrix z z
      let θ := Real.pi / m
      let V := fun i => B' i * (1 + ((Real.cos θ : ℂ) + Complex.I * Real.sin θ - 1) • P i)
      let J := fun i => ((B' i ⊗ₖ (1 : Matrix (Qubits n) (Qubits n) ℂ)) *
        ((Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • S i)).submatrix id z
      IsDensityMatrix σ ∧
      (∀ i < L, B' i ∈ unitary _ ∧ (S i)ᴴ = S i ∧ S i * S i = 1 ∧ P i * P i = P i) ∧
      ∃ (w : Qubits T × Qubits n ≃ Qubits r)
        (E : (i : ℕ) → (Fin i → Qubits n) → Matrix (Qubits C.N) D ℂ)
        (s : ℕ) (e : Qubits n × Qubits s ≃ Qubits C.N)
        (R : (Fin L → Qubits n) → Matrix (Qubits s) (Qubits r) ℂ),
      let p := fun l => C.ports (.inl l)
      let f := fun x : (Qubits n × Qubits T) × Qubits n => (x.1.1,w (x.1.2,x.2))
      let flip := fun x : (Qubits n × Qubits T) × Qubits n => ((x.2,x.1.2),x.1.1)
      let Id := (1 : Matrix (Qubits n) (Qubits n) ℂ)
      σ.submatrix w w = pureDensity (minusRegister T) ⊗ₖ pureDensity (act u (phi a)) ∧
      ((List.range L).foldl (fun A i => V i * A) 1).submatrix f f =
        ((historyUnitary (transportedGate u W) h)ᴴ ⊗ₖ Id) *
        (historyUnitary W h ⊗ₖ Id).submatrix flip id ∧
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
