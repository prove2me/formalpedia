-- Prove2me | Theorems.hex_95.hex_b4.Thm_GlobalTheory_Mem_R3_GoodSet_unique
-- name    : GlobalTheory.Mem.R3.GoodSet.unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:45:22.196702+00:00
-- url     : https://prove2.me/theorems/95b416cc-fa88-59c1-9488-2fcdb4eead20
-- title:
--   Good Set: unique
-- statement:
--   The Good Set construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsAbsIrrCharCompIff.lean#L238-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsAbsIrrCharCompIff.lean#L238-L240

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_24.hex_e6.Def_Formalism_LocalToGlobal_Columns_GoodXgE
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_2a.hex_58.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsAbsIrrCharCompIff
import Theorems.hex_58.hex_40.Thm_Formalism_HC_An_Induces_unique
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_0e.hex_9f.Thm_Formalism_L2_Col_CharT_WeilTied_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_4f.hex_e3.Thm_GlobalTheory_Published_IsArtinMap_unique
import Theorems.hex_da.hex_be.Thm_GlobalTheory_Published_IsHilbertClassField_unique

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (X : Stages) {px : PreX X.B.toPre} (I : ColIn X.B px)

theorem GlobalTheory.Mem.R3.GoodSet.unique {eR : Gc X.B px ≃* G0g X.toD7.nd} {Xg Xg' : Finset (Gc X.B px → X.B.LL)}
    (h : GoodSet X (px := px) eR Xg) (h' : GoodSet X (px := px) eR Xg') : Xg = Xg' := by sorry
