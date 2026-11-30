-- Prove2me | Theorems.hex_b5.hex_16.Thm_FixedMachinePrec_annotated_intervals_with_separator_marks
-- name    : FixedMachinePrec.annotated_intervals_with_separator_marks
-- status  : Open
-- author  : @kj
-- created : 2026-11-27T09:58:26.404864+00:00
-- url     : https://prove2.me/theorems/b516f631-8a1b-4d4d-9c7a-f59989180bc4
-- title:
--   Annotated intervals with working-frame separator conditions
-- statement:
--   Construct the recursively marked intervals and their child boundary/qualifier invariants. For each marked slot specify the working orientation and its strict and weak cones. A same-direction mark separates a bounded global cutoff on the parent. An opposite-side mark before the center separates the two-literal cutoff on the processed side; the center controls late jobs in the first cutoff literal. The center itself uses the same-direction alternative. These are temporal separator conditions, without assuming any formula for a marked prefix in the input orientation.
-- source:
--   Auxiliary result for K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, 1 November 2026, arXiv:2611.09392v1, §§7.3–7.5; annotated hierarchy and the hypotheses of “A linear formula budget”, part (5), same-direction and opposite-side marks.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

namespace FixedMachinePrec

theorem annotated_intervals_with_separator_marks {N : ℕ} (m : ℕ) (prec : Fin N → Fin N → Prop) [DecidableRel prec] (hm : 3 ≤ m) (hp : IsStrictOrder' prec) (rank : Fin N → ℕ) (hr : IsTopoRank prec rank)
    (hf : ∃ S, IsFullSchedule prec m Finset.univ S)
    (walk : ∀ (p : Fin N → Fin N → Prop) [DecidableRel p], IsStrictOrder' p → ∀ U pri S,
      IsPriorityList p U pri → IsNormalized p m U pri S → ∀ k s, k < U.card → Separates p S (priorityPrefix pri k) s →
      ∃ t ≥ s, Separates p S (priorityPrefix pri k) t ∧ Separates p S (priorityPrefix pri (k+1)) t) :
let F := family prec rank m
    let atom := F 1
    ∃ D : Finset (Finset (Fin N)), (m < N → Finset.univ ∈ D) ∧
      (∀ V ∈ D, V = Finset.univ ∨ ∃ (τ : Fin N → ℕ) (a p q b : ℕ) (L : Finset (Fin N)),
          a ≤ p ∧ p < q ∧ q ≤ b ∧ (∀ x, x ∈ V ↔ p < τ x ∧ τ x < q) ∧
          ∃ Q ∈ F (3*m), ∃ P ∈ atom, ∃ B ∈ atom,
            (∀ x ∈ V, x ∈ Q ↔ x ∉ L) ∧ (∀ x ∈ V \ L, x ∈ P) ∧ (∀ x ∈ P, τ x < q) ∧
            (∀ x ∈ B, τ x ≤ p) ∧ (∀ x ∈ Q, τ x ≤ p → x ∈ B) ∧
          ∃ X ∈ atom, ∃ Y ∈ atom, ∃ Z ∈ atom,
            (∀ x ∈ V ∩ L, x ∈ X ∩ Y) ∧ (∀ x ∈ X, p < τ x) ∧ (∀ x ∈ Y, τ x < b) ∧
            (∀ x ∈ Z, q ≤ τ x) ∧
            ((∃ H ∈ F m, (∀ x, a < τ x → τ x < b → (x ∈ L ↔ x ∈ Y ∧ x ∉ H)) ∧
              (∀ x ∈ L, q ≤ τ x → x ∈ Z)) ∨
             ∃ A ∈ atom, ∃ R ∈ atom, ∃ C ∈ atom, ∃ v, q ≤ v ∧
              (∀ x, a < τ x → τ x < b → (x ∈ L ↔ x ∉ A ∧ x ∈ R)) ∧
              (∀ x ∈ C, v ≤ τ x) ∧ (∀ x ∈ L, v ≤ τ x → x ∈ C) ∧
              (∀ x ∈ L, q ≤ τ x → τ x < v → x ∈ Z))) ∧
      ∀ W ∈ D, m < W.card → ∃ S marks, IsFullSchedule prec m W S ∧ marks ≠ [] ∧
        marks.Pairwise (· < ·) ∧ (∀ t ∈ marks, 1 ≤ t ∧ t ≤ S.length) ∧
        (∀ t ∈ marks, ∃ (τ : Fin N → ℕ) (q : ℕ),
          ((∀ x, x ∈ slotsBetween S 0 t ↔ x ∈ W ∧ τ x < q) ∨
           (∀ x, x ∈ slotsBetween S 0 t ↔ x ∈ W ∧ q < τ x)) ∧
          ∃ P ∈ atom, ∃ Dq ∈ atom, ∃ wP ∈ atom, ∃ wD ∈ atom,
          (∀ x ∈ W, x ∈ P → τ x < q) ∧ (∀ x ∈ W, x ∈ Dq → q < τ x) ∧
          (∀ x ∈ W, x ∈ wP ↔ x ∈ P ∨ τ x = q) ∧ (∀ x ∈ W, x ∈ wD ↔ x ∈ Dq ∨ τ x = q) ∧
          ((∃ H ∈ F (m+1), (∀ x ∈ W, τ x < q → x ∉ H → x ∈ P) ∧
                   (∀ x ∈ W, q < τ x → x ∈ H → x ∈ Dq)) ∨
           ∃ H₀ ∈ atom, ∃ R ∈ atom, ∃ wV ∈ atom, ∃ v, q < v ∧
             (∀ x ∈ W, x ∈ wV → v ≤ τ x) ∧ (∀ x ∈ W, v ≤ τ x → x ∈ H₀ → x ∈ wV) ∧
             (∀ x ∈ W, τ x < q → x ∉ H₀ ∩ R → x ∈ P) ∧
             (∀ x ∈ W, q < τ x → τ x < v → x ∈ H₀ ∩ R → x ∈ Dq))) ∧
        ∀ A ∈ gaps S marks, A.Nonempty → (A ∈ D ∧ m < A.card ∧ A.card < W.card) ∨
          (A.card = m ∧ IsAntichainSet prec A)   := by sorry

end FixedMachinePrec
