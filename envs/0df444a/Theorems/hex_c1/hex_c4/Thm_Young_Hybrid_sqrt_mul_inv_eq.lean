-- Prove2me | Theorems.hex_c1.hex_c4.Thm_Young_Hybrid_sqrt_mul_inv_eq
-- name    : Young.Hybrid.sqrt_mul_inv_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:37:44.725473+00:00
-- url     : https://prove2.me/theorems/c1c441b1-472b-5e9b-a664-d95067482f96
-- title:
--   Lemma sqrt_mul_inv_eq (module DualShift)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem sqrt_mul_inv_eq {N x : ℝ} (hN : 0 < N) (hx : 0 < x) :
--       (N * x) ^ (1 / 2 : ℝ) * x⁻¹ = (N / x) ^ (1 / 2 : ℝ)
--   ```
--
--   It is used in the proofs of `Young.Hybrid.dual_shift_gen`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DualShift`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DualShift.lean#L161-L167

import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.sqrt_mul_inv_eq {N x : ℝ} (hN : 0 < N) (hx : 0 < x) :
    (N * x) ^ (1 / 2 : ℝ) * x⁻¹ = (N / x) ^ (1 / 2 : ℝ) := by sorry
