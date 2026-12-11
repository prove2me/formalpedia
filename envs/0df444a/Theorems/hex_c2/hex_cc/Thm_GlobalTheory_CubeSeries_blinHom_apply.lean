-- Prove2me | Theorems.hex_c2.hex_cc.Thm_GlobalTheory_CubeSeries_blinHom_apply
-- name    : GlobalTheory.CubeSeries.blinHom_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T21:14:49.991506+00:00
-- url     : https://prove2.me/theorems/c2cce2f5-43b6-5dd1-b310-55ac39e19096
-- title:
--   Cube Series: blin Hom apply
-- statement:
--   The Cube Series construction uses the blin Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfPderivOfBlinKill.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfPderivOfBlinKill.lean#L52-L54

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

theorem GlobalTheory.CubeSeries.blinHom_apply [Finite K] (M : K → K' → ℤ) (F : MvPowerSeries (K × ρ) S) :
    blinHom M F = blin M F := by sorry
