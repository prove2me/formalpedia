-- Prove2me | Theorems.hex_67.hex_b1.Thm_HKOT23_TraceMoments_moment_transfer_tail
-- name    : HKOT23.TraceMoments.moment_transfer_tail
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-27T11:09:32.905121+00:00
-- url     : https://prove2.me/theorems/67b1d830-dca7-4672-80e5-072907f7ba91
-- title:
--   Trace-moment comparison implies an operator-norm tail bound
-- statement:
--   Let A be a finite family of complex Hermitian n by n matrices, with n positive, and let its weights be nonnegative. Suppose the weighted even trace moment differs from a reference value by at most e. If the reference plus e is at most delta times t^(2p), where t is positive, then the total weight of matrices with operator norm greater than t is at most delta. Weights need not sum to one. This is a supporting finite-distribution lemma for the moment-transfer and Markov step in HKOT23 C.1, not the tomography theorem or a design-construction result.
-- source:
--   Supporting lemma for Haah--Kothari--O'Donnell--Tang, arXiv:2302.14066v2, Appendix C, p. 40, Eq. (108). https://arxiv.org/pdf/2302.14066v2

import Mathlib
open scoped Matrix.Norms.L2Operator

theorem HKOT23.TraceMoments.moment_transfer_tail {Ω : Type*} [Fintype Ω] {n : ℕ} (hn : 0 < n)
    (weights : Ω → ℝ) (hweights : ∀ x, 0 ≤ weights x)
    (A : Ω → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ x, (A x).IsHermitian)
    (p : ℕ) (t : ℝ) (ht : 0 < t) (reference error δ : ℝ)
    (hcomparison : |(∑ x, weights x * (Matrix.trace ((A x)^(2*p))).re)
      -reference| ≤ error)
    (hbudget : reference+error ≤ δ*t^(2*p)) :
    (∑ x, if t < ‖A x‖ then weights x else 0) ≤ δ := by sorry
