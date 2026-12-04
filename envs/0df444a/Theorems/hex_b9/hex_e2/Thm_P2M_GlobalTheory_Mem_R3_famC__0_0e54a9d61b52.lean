-- Prove2me | Theorems.hex_b9.hex_e2.Thm_P2M_GlobalTheory_Mem_R3_famC__0_0e54a9d61b52
-- name    : P2M_GlobalTheory_Mem_R3_famC__0_0e54a9d61b52
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:50:24.705501+00:00
-- url     : https://prove2.me/theorems/b9e23238-62f9-50ab-b8b1-34a964167732
-- title:
--   P2 M Global Theory Mem R3 fam C  0 0e54a9d61b52: P2 M Global Theory Mem R3 fam C  0 0e54a9d61b52
-- statement:
--   The P2 M Global Theory Mem R3 fam C  0 0e54a9d61b52 construction uses the P2 M Global Theory Mem R3 fam C  0 0e54a9d61b52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsAbsIrrCharCompIff.lean#L138-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsAbsIrrCharCompIff.lean#L138-L138

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_24.hex_e6.Def_Formalism_LocalToGlobal_Columns_GoodXgE
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_2a.hex_58.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsAbsIrrCharCompIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR.Links GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3
variable {B : Base} {px : PreX B.toPre} (I : ColIn B px)
variable (hX : B.fields.Ok) (U : Set I.ι) (Xg : Finset (Gc B px → B.LL)) (tr : TrI B px)

theorem P2M_GlobalTheory_Mem_R3_famC__0_0e54a9d61b52 : (famC I hX U Xg tr).A.μ0 = mu0F (X := B.fields) (tuOf I U) := by sorry

alias «GlobalTheory».«Mem».«R3».«famC_μ0» := P2M_GlobalTheory_Mem_R3_famC__0_0e54a9d61b52
