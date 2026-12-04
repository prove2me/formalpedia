-- Prove2me | Theorems.hex_50.hex_13.Thm_P2M_GlobalTheory_UPel_Sm_Model_mem_L__d1dfb8874e22
-- name    : P2M_GlobalTheory_UPel_Sm_Model_mem_L__d1dfb8874e22
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:34:51.84759+00:00
-- url     : https://prove2.me/theorems/5013cf0f-05a6-5d50-824b-94772eb4a69d
-- title:
--   P2 M Global Theory UPel Sm Model mem L  d1dfb8874e22: P2 M Global Theory UPel Sm Model mem L  d1dfb8874e22
-- statement:
--   The P2 M Global Theory UPel Sm Model mem L  d1dfb8874e22 construction uses the P2 M Global Theory UPel Sm Model mem L  d1dfb8874e22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/KottwitzDimSignatureOneOne.lean#L146-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/KottwitzDimSignatureOneOne.lean#L146-L146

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

theorem P2M_GlobalTheory_UPel_Sm_Model_mem_L__d1dfb8874e22 (x : k × k) : x ∈ L₁ k ↔ x.2 = 0 := by sorry

alias «GlobalTheory».«UPel».«Sm».«Model».«mem_L₁» := P2M_GlobalTheory_UPel_Sm_Model_mem_L__d1dfb8874e22
