-- Prove2me | Theorems.hex_c3.hex_fb.Thm_HKOT23_FiniteDecoder_hkot_sample_budget
-- name    : HKOT23.FiniteDecoder.hkot_sample_budget
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T18:55:04.9218+00:00
-- url     : https://prove2.me/theorems/c3fb1ebb-2289-5f09-8f2c-ffb87d444a09
-- title:
--   Power-of-two sample budget for finite HKOT tomography
-- statement:
--   Choose a power-of-two batch size meeting the HKOT rounded-estimator tail threshold while preserving the linear bound in dimension and inverse error.
-- source:
--   Haah et al., https://arxiv.org/abs/2302.14066, Appendix C

import Mathlib

theorem HKOT23.FiniteDecoder.hkot_sample_budget (d : ℕ) (hd : 1 ≤ d) (τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 1/2) :
    let r₀ := Real.sqrt τ/2000
    ∃ h : ℕ, 16*145920*(204*(d:ℝ))/r₀^2 ≤ (2:ℝ)^h ∧
      (2:ℝ)^h ≤ (4*16*145920*204*4000000)*(d:ℝ)/τ := by sorry
