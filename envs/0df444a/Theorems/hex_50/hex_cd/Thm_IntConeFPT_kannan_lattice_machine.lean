-- Prove2me | Theorems.hex_50.hex_cd.Thm_IntConeFPT_kannan_lattice_machine
-- name    : IntConeFPT.kannan_lattice_machine
-- status  : Proved
-- author  : @ohnesorgefelix
-- created : 2026-12-01T12:43:40.291445+00:00
-- url     : https://prove2.me/theorems/50cd0014-f60d-5813-afc7-e8e885ea4be8
-- title:
--   A machine for HKZ reduction and lattice enumeration in time (C(k+1))^{C(k+1)}·poly (Kannan)
-- statement:
--   There are a constant $C$ and a machine $P$ (IntConeFPT machine model) such that for every $k$, every positive definite rational Gram form $G$ on $\mathbb Q^k$ and every integer basis $b$ of $\mathbb Z^k$:
--   (mode 0) on the encoded input $(0,G)$, $P$ outputs an integer basis $b$ of $\mathbb Z^k$ (unimodular) that is HKZ-reduced and size-reduced with respect to $G$; projected squared lengths are written variationally as $Q_i(v)=\inf_{t\in\mathbb R^i}\|v-\sum_{j<i}t_jb_j\|_G^2$;
--   (mode 1) on input $(1,G,b,p,i,R^2)$ with $b$ HKZ-reduced, a rational centre $p$, a level $i\le k$ and a radius with $R^2\le 4k^4\,Q_t(b_t)$ for some $t\le i$, $P$ outputs exactly the list (without repetitions) of all integer tails $(c_i,\dots,c_{k-1})$ with $Q_i(\sum_j c_jb_j-p)\le R^2$.
--   Both modes run within $(C(k+1))^{C(k+1)}\cdot(\text{input length}+2)^C$ steps.
-- source:
--   R. Kannan, Minkowski's convex body theorem and integer programming, Math. Oper. Res. 12 (1987), §§2–3 (HKZ reduction, enumeration); U. Fincke and M. Pohst, Math. Comp. 44 (1985); G. Hanrot and D. Stehlé, CRYPTO 2007 (enumeration bounds on HKZ bases); used in Jansen–Ohnesorge–Schumacher, arXiv:2609.31328, Lemma 13

import Mathlib
import Definitions.hex_10.hex_1d.Def_OnlineCRS_Combine_Sym
import Definitions.hex_a0.hex_30.Def_OnlineCRS_Combine_bit
import Definitions.hex_7d.hex_b2.Def_IntConeFPT_Machine
import Definitions.hex_87.hex_2c.Def_BuhaiPapers_Background_Encoding
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_a2.hex_96.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_IntBinary
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary

open OnlineCRS.Combine Turing.MultiTapeTM

namespace IntConeFPT

theorem kannan_lattice_machine :
    ∃ (C : ℕ) (P : Machine), ∀ (k : ℕ) (G : Matrix (Fin k) (Fin k) ℚ) (bZ : Fin k → Fin k → ℤ),
      let sw : List Bool → List Sym := fun u => u.map bit
      let encQ := encPair encUnary (encPair (encPair (encList (encList Encoding.encRat))
        (encList (encList encIntBin))) (encPair (encList Encoding.encRat) (encPair encUnary Encoding.encRat)))
      let rowsQ : List (List ℚ) := List.ofFn fun a => List.ofFn (G a)
      let rowsZ : (Fin k → Fin k → ℤ) → List (List ℤ) := fun b => List.ofFn fun a => List.ofFn (b a)
      let ans : List (List ℤ) → List Sym := fun L => sw (encList (encList encIntBin) L)
      let Tm : List Sym → ℝ := fun w =>
        ((C * (k + 1) : ℕ) : ℝ) ^ (C * (k + 1)) * ((w.length : ℝ) + 2) ^ C
      -- the quadratic form and the projected squared lengths w.r.t. a basis `b`
      let Q : (Fin k → ℝ) → ℝ := fun v => ∑ a, ∑ c, v a * (G a c : ℝ) * v c
      let vec : (Fin k → Fin k → ℤ) → (Fin k → ℤ) → (Fin k → ℝ) := fun b c s =>
        ∑ j, (c j : ℝ) * (b j s : ℝ)
      let row : (Fin k → Fin k → ℤ) → Fin k → (Fin k → ℝ) := fun b j s => (b j s : ℝ)
      let Qi : (Fin k → Fin k → ℤ) → ℕ → (Fin k → ℝ) → ℝ := fun b i v =>
        ⨅ t : {t : Fin k → ℝ // ∀ j : Fin k, i ≤ j.val → t j = 0}, Q (v - ∑ j, t.1 j • row b j)
      let IsHKZ : (Fin k → Fin k → ℤ) → Prop := fun b =>
        ∀ (i : Fin k) (c : Fin k → ℤ), Qi b i (vec b c) ≠ 0 → Qi b i (row b i) ≤ Qi b i (vec b c)
      let IsSizeRed : (Fin k → Fin k → ℤ) → Prop := fun b =>
        ∀ (i j : Fin k), j < i → ∀ m : ℤ, Qi b j (row b i) ≤ Qi b j (row b i + (m : ℝ) • row b j)
      G.PosDef → IsUnit (Matrix.of bZ).det →
        -- mode 0: HKZ reduction
        (∃ b' : Fin k → Fin k → ℤ,
          (∃ U : Matrix (Fin k) (Fin k) ℤ, IsUnit U.det ∧ Matrix.of b' = U * Matrix.of bZ) ∧
          IsHKZ b' ∧ IsSizeRed b' ∧
          RunsWithin P (sw (encQ (0, ((rowsQ, rowsZ bZ), ([], (0, 0))))))
            (ans (rowsZ b')) (Tm (sw (encQ (0, ((rowsQ, rowsZ bZ), ([], (0, 0)))))))) ∧
        -- mode 1: tail enumeration on an HKZ basis
        (IsHKZ bZ → ∀ (p : Fin k → ℚ) (i : ℕ) (R2 : ℚ), i ≤ k →
          (∃ t : Fin k, t.val ≤ i ∧ (R2 : ℝ) ≤ 4 * (k : ℝ) ^ 4 * Qi bZ t (row bZ t)) →
          ∃ L : List (Fin k → ℤ), L.Nodup ∧
            (∀ c : Fin k → ℤ, c ∈ L ↔ ((∀ j : Fin k, j.val < i → c j = 0) ∧
              Qi bZ i (vec bZ c - fun s => (p s : ℝ)) ≤ (R2 : ℝ))) ∧
            RunsWithin P (sw (encQ (1, ((rowsQ, rowsZ bZ), (List.ofFn p, (i, R2))))))
              (ans (L.map List.ofFn))
              (Tm (sw (encQ (1, ((rowsQ, rowsZ bZ), (List.ofFn p, (i, R2)))))))) := by sorry

end IntConeFPT
