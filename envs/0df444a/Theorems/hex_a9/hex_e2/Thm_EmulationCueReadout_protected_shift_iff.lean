-- Prove2me | Theorems.hex_a9.hex_e2.Thm_EmulationCueReadout_protected_shift_iff
-- name    : EmulationCueReadout.protected_shift_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T10:40:12.898427+00:00
-- url     : https://prove2.me/theorems/a9e23099-bd7d-5f2b-99f6-2c98ecdaf3ed
-- title:
--   A certificate for changing one linear cue response while protecting the others
-- statement:
--   A single vector of real weight changes is subject to coordinate bounds |d_j| ≤ c_j. For each protected cue b_i, its scalar response may change by at most h_i in absolute value. The vector a is the target cue, and t is a signed response change prescribed exactly. With nonnegative bounds and tolerances, prove that a feasible shared d exists if and only if every real coefficient vector λ satisfies |t| ≤ Σ_j c_j |a_j − Σ_i λ_i b_ij| + Σ_i h_i |λ_i|. Empty index sets, dependent cues, zero bounds, and equality at the boundary are included.
-- source:
--   Finite linear-feasibility exercise drawing on J. Farkas, Theorie der einfachen Ungleichungen (1902), https://doi.org/10.1515/crll.1902.124.1 . The preserved-input interpretation is motivated by G. Zeng et al., Continual learning of context-dependent processing in neural networks (2019), https://doi.org/10.1038/s42256-019-0080-x . The coordinate caps and tolerances for all protected cues are specified in this exercise.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace EmulationCueReadout
theorem protected_shift_iff (n m : Nat) (target cap : Fin n → ℝ)
    (cue : Fin m → Fin n → ℝ) (tol : Fin m → ℝ) (t : ℝ)
    (hc : ∀ j, 0 ≤ cap j) (htol : ∀ i, 0 ≤ tol i) :
    (∃ change : Fin n → ℝ, (∀ j, |change j| ≤ cap j) ∧
      (∀ i, |∑ j, cue i j * change j| ≤ tol i) ∧
      (∑ j, target j * change j) = t) ↔
    ∀ coeff : Fin m → ℝ,
      |t| ≤ (∑ j, cap j * |target j - ∑ i, coeff i * cue i j|) +
        ∑ i, tol i * |coeff i| := by sorry
end EmulationCueReadout
