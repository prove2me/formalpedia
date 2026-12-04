-- Prove2me | Theorems.hex_95.hex_dd.Thm_GlobalTheory_RowGood_hasType_flag1
-- name    : GlobalTheory.RowGood.hasType_flag1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:22:28.472483+00:00
-- url     : https://prove2.me/theorems/95dd4a4b-3b3a-52ca-8b89-00d7ead7b0aa
-- title:
--   Row Good: has Type flag1
-- statement:
--   The Row Good construction uses the has Type flag1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodProjectorEqGoodIdempotentTypePlaces.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodProjectorEqGoodIdempotentTypePlaces.lean#L17-L24

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLiftAt
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Definitions.hex_9a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorEqGoodIdempotentTypePlaces
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.TypeRec GlobalTheory.TypeVec
attribute [local instance] GlobalTheory.TypeRec.factG Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.RowGood
variable {D : D7} {V : HSp D} {β : GL (Fin V.rank) (EAf D)} {L : LevDat D.host.E ℂ V.rank}

theorem GlobalTheory.RowGood.hasType_flag1 {P : LevelP L.Pg L.r ℂ} {F : Theta.GA D V → ℂ} (h : HasType V β (withP L P) F) : HasType V β (flag1L L) F := by sorry
