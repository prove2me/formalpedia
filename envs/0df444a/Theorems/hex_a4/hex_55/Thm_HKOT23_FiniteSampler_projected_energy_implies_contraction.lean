-- Prove2me | Theorems.hex_a4.hex_55.Thm_HKOT23_FiniteSampler_projected_energy_implies_contraction
-- name    : HKOT23.FiniteSampler.projected_energy_implies_contraction
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T11:31:03.604027+00:00
-- url     : https://prove2.me/theorems/a4555fec-caa8-5e79-9a96-cfc7d1a59109
-- title:
--   Convert a projected quadratic-form bound to operator norm contraction
-- statement:
--   A symmetric operator with a positive quadratic form and spectral upper bound on the complement of an invariant projection has the corresponding norm contraction after subtracting that projection.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
open ContinuousLinearMap InnerProductSpace

open Classical in
theorem HKOT23.FiniteSampler.projected_energy_implies_contraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T P : E →L[ℂ] E) (gamma : ℝ) (hg : 0 ≤ gamma) (hg' : gamma ≤ 1)
    (hT : T.IsSymmetric) (hP : P.IsSymmetric)
    (hTP : T*P=P) (hPT : P*T=P) (hPP : P*P=P) (hcomp : ‖1-P‖ ≤ 1)
    (hEnergy : ∀ x, P x = 0 →
      0 ≤ (inner ℂ (T x) x).re ∧ (inner ℂ (T x) x).re ≤ (1-gamma)*‖x‖^2) :
    ‖T-P‖ ≤ 1-gamma := by sorry
