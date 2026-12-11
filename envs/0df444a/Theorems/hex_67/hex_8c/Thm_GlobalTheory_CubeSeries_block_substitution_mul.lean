-- Prove2me | Theorems.hex_67.hex_8c.Thm_GlobalTheory_CubeSeries_block_substitution_mul
-- name    : GlobalTheory.CubeSeries.block_substitution_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T21:09:53.48056+00:00
-- url     : https://prove2.me/theorems/678c8eb6-8f70-57f6-975d-55ba06031e49
-- title:
--   Cube Series: block substitution mul
-- statement:
--   The Cube Series construction uses the block substitution mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfPderivOfBlinKill.lean#L88-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfPderivOfBlinKill.lean#L88-L89

import Mathlib
import Definitions.hex_39.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CubeRatio
import Definitions.hex_9f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalLogEqSumOfMultiplicativeParam
import Definitions.hex_8c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfPderivOfBlinKill
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CubeSeries
open MvPowerSeries GlobalTheory.RayHoriz.CubeNorm
variable {S : Type} [CommRing S] {ρ : Type}
variable {K K' K'' : Type} [Fintype K'] [Fintype K'']
variable [Finite ρ]
variable [Finite K] (M : K → K' → ℤ) (v : K' → ℤ)

theorem GlobalTheory.CubeSeries.block_substitution_mul (g h : MvPowerSeries ρ S) : blin1 v (g * h) = blin1 v g * blin1 v h := by sorry
