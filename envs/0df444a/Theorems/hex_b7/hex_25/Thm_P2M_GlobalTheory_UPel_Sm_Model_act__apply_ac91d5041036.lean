-- Prove2me | Theorems.hex_b7.hex_25.Thm_P2M_GlobalTheory_UPel_Sm_Model_act__apply_ac91d5041036
-- name    : P2M_GlobalTheory_UPel_Sm_Model_act__apply_ac91d5041036
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:02:46.141411+00:00
-- url     : https://prove2.me/theorems/b7252e17-3763-58bc-bd6a-61cbb9fae36c
-- title:
--   P2 M Global Theory UPel Sm Model act  apply ac91d5041036: P2 M Global Theory UPel Sm Model act  apply ac91d5041036
-- statement:
--   The P2 M Global Theory UPel Sm Model act  apply ac91d5041036 construction uses the P2 M Global Theory UPel Sm Model act  apply ac91d5041036 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/KottwitzDimSignatureOneOne.lean#L195-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/KottwitzDimSignatureOneOne.lean#L195-L196

import Mathlib
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_f2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsObjMap
import Definitions.hex_da.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ObjMapCompAlt
import Definitions.hex_b1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LbIsoPullCompOfEq
import Definitions.hex_bd.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KottwitzDimSignatureOneOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.Sm GlobalTheory.UPel.Sm.Model
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel
variable (k : Type) [Field k]

theorem P2M_GlobalTheory_UPel_Sm_Model_act__apply_ac91d5041036 (a : k × k) (x : Fin 4 → k) : act₄ k a x = ![a.1 * x 0, a.1 * x 1, a.2 * x 2, a.2 * x 3] := by sorry

alias «GlobalTheory».«UPel».«Sm».«Model».«act₄_apply» := P2M_GlobalTheory_UPel_Sm_Model_act__apply_ac91d5041036
