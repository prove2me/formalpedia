-- Prove2me | Theorems.hex_b5.hex_c6.Thm_GlobalTheory_UPel_HT_EtLev_LevCrt_smul_mem_iSub_mul
-- name    : GlobalTheory.UPel.HT.EtLev.LevCrt.smul_mem_iSub_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T23:03:18.611925+00:00
-- url     : https://prove2.me/theorems/b5c62641-3102-5b34-ab91-f719a1e40779
-- title:
--   Lev Crt: smul mem i Sub mul
-- statement:
--   The Lev Crt construction uses the smul mem i Sub mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPPowerLevelFromPrimesAboveP.lean#L28-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPPowerLevelFromPrimesAboveP.lean#L28-L39

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_92.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPPowerLevelFromPrimesAboveP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev GlobalTheory.UPel.HT.EtLev.LevCrt
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {Q : Type} [CommGroup Q]

theorem GlobalTheory.UPel.HT.EtLev.LevCrt.smul_mem_iSub_mul {I J : Ideal (𝓞 D.F)} {a : 𝓞 D.F} (ha : a ∈ I) {y : D.La} (hy : y ∈ iSub D J) :
    algebraMap (𝓞 D.F) D.O a • y ∈ iSub D (I * J) := by sorry
