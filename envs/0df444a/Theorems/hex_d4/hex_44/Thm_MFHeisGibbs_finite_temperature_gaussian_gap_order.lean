-- Prove2me | Theorems.hex_d4.hex_44.Thm_MFHeisGibbs_finite_temperature_gaussian_gap_order
-- name    : MFHeisGibbs.finite_temperature_gaussian_gap_order
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T07:27:33.85061+00:00
-- url     : https://prove2.me/theorems/d444544f-94c4-558b-b6d7-ab68312fd9a6
-- title:
--   Finite-temperature spectral gap phase diagram for the Gaussian sampler
-- statement:
--   For every admissible KMS filter and every finite inverse temperature β ≥ 0, the Gaussian sampler has a scalar kernel. Its spectral gap has order one for β < 2, order n^(-1/2) at β = 2 and order n^(-1) for β > 2. The bounds hold for every n ≥ 2, with constants independent of n. The Gaussian width is any positive real number.
-- source:
--   Raikovich, Mák, Czabán and Gilyén, https://arxiv.org/abs/2610.06818, Theorem 1 (finite-temperature Gaussian clause).

import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_d8.hex_4e.Def_MFHeisGibbs_Gap

namespace MFHeisGibbs

theorem finite_temperature_gaussian_gap_order (f : ℝ → ℂ) (hf : IsKMSFilter f) (s : ℝ) (hs : 0 < s) (β : ℝ) (hβ : 0 ≤ β) : GapOrder (LFall β s f) (phase β) := by sorry

end MFHeisGibbs
