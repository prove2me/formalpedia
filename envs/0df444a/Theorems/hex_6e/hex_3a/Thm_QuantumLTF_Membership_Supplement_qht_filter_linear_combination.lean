-- Prove2me | Theorems.hex_6e.hex_3a.Thm_QuantumLTF_Membership_Supplement_qht_filter_linear_combination
-- name    : QuantumLTF.Membership.Supplement.qht_filter_linear_combination
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-07T10:41:51.185322+00:00
-- url     : https://prove2.me/theorems/6e3aafd9-bd25-59f0-a093-b6a6b17c5ed9
-- title:
--   Finite spectral projection of an approximate superposition
-- statement:
--   Apply the contractive filter to the approximation residual. Each targeted basis vector has a bounded filter error. The Euclidean Cauchy–Schwarz inequality controls the sum of those errors after weighting by the coefficients.
-- source:
--   Hermite circuit formalization for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem QuantumLTF.Membership.Supplement.qht_filter_linear_combination {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {L : ℕ} (T : E →L[ℂ] F) (hT : ∀ v, ‖T v‖ ≤ ‖v‖)
    (u : Fin L → E) (x : E) (v : F) (k : Fin L) (c : EuclideanSpace ℂ (Fin L))
    {ε r : ℝ} (hε : 0 ≤ ε)
    (hx : ‖x - ∑ j : Fin L, c j • u j‖ ≤ r)
    (hU : ∀ j, ‖T (u j) - (if j = k then v else 0)‖ ≤ ε) :
    ‖T x - c k • v‖ ≤ r+Real.sqrt (L:ℝ)*‖c‖*ε := by sorry
