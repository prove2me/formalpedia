-- Prove2me | Theorems.hex_83.hex_8a.Thm_MFHeisGibbs_finite_temperature_coherent_gap_order
-- name    : MFHeisGibbs.finite_temperature_coherent_gap_order
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T07:27:30.080225+00:00
-- url     : https://prove2.me/theorems/838a72f7-09bb-5993-b008-3a032d5e3e11
-- title:
--   Finite-temperature spectral gap phase diagram for the coherent sampler
-- statement:
--   For every admissible KMS filter and every finite inverse temperature β ≥ 0, the coherent sampler has a scalar kernel. Its spectral gap has order one for β < 2, order n^(-1/2) at β = 2 and order n^(-1) for β > 2. The bounds hold for every n ≥ 2, with constants independent of n.
-- source:
--   Raikovich, Mák, Czabán and Gilyén, https://arxiv.org/abs/2610.06818, Theorem 1 (finite-temperature coherent clause).

import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_d8.hex_4e.Def_MFHeisGibbs_Gap

namespace MFHeisGibbs

theorem finite_temperature_coherent_gap_order (f : ℝ → ℂ) (hf : IsKMSFilter f) (β : ℝ) (hβ : 0 ≤ β) : GapOrder (LC β f) (phase β) := by sorry

end MFHeisGibbs
