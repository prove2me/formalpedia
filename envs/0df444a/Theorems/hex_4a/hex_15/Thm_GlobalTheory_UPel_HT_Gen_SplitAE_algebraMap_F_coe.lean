-- Prove2me | Theorems.hex_4a.hex_15.Thm_GlobalTheory_UPel_HT_Gen_SplitAE_algebraMap_F_coe
-- name    : GlobalTheory.UPel.HT.Gen.SplitAE.algebraMap_F_coe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:44:44.522428+00:00
-- url     : https://prove2.me/theorems/4a152559-da48-5d80-b7d3-ef0d51df97b5
-- title:
--   Split AE: algebra Map F coe
-- statement:
--   The Split AE construction uses the algebra Map F coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AlgebraMapFCoe.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AlgebraMapFCoe.lean#L52-L56

import Mathlib
import Definitions.hex_d1.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGDatumOneOneOne
import Definitions.hex_31.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgebraMapFCoe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.Gen.SplitAE
variable (G : GDatum)

theorem GlobalTheory.UPel.HT.Gen.SplitAE.algebraMap_F_coe (c : 𝓞 G.F) :
    algebraMap G.F (ℚ ⊗[ℤ] G.O) (c : G.F) = (1 : ℚ) ⊗ₜ[ℤ] algebraMap (𝓞 G.F) G.O c := by sorry
