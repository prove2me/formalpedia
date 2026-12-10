-- Prove2me | Theorems.hex_75.hex_fb.Thm_GlobalTheory_Core_Rk_TrueModel_isPerTrue_unique
-- name    : GlobalTheory.Core.Rk.TrueModel.isPerTrue_unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T12:57:32.780041+00:00
-- url     : https://prove2.me/theorems/75fbdbb1-3e38-5a4a-b837-e64f639e0d8c
-- title:
--   True Model: is Per True unique
-- statement:
--   The True Model construction uses the is Per True unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/AmbIsTrueOfAmbTrue.lean#L281-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/AmbIsTrueOfAmbTrue.lean#L281-L282

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BuiltCols
import Definitions.hex_d1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingOfIsFormsOf
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_89.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvLgCanonical
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsRowValNeZero
import Definitions.hex_6b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivHermitianFrameNormAtComplexPlaceStatement
import Definitions.hex_60.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroColumnsClassSumFormPosDefStatement
import Definitions.hex_e4.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowsPrescribedUnitaryFormsStandInsStatement
import Definitions.hex_3d.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralFormsHermLatticeGoodAndComplexBasis
import Definitions.hex_a4.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDivStageStandIn
import Definitions.hex_3c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitsOrderOfEq
import Definitions.hex_d7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCombOfMemClosureFinset
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSStageUnconditional
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_b9.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AmbIsTrueOfAmbTrue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Df
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.TrueModel
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws)

theorem GlobalTheory.Core.Rk.TrueModel.isPerTrue_unique {u : B.Word} {j e e'} (h : IsPerTrue I l u j e) (h' : IsPerTrue I l u j e') : e = e' := by sorry
