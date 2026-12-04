-- Prove2me | Theorems.hex_9c.hex_4b.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_normal_form_model_point
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.normal_form_model_point
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:09:50.134554+00:00
-- url     : https://prove2.me/theorems/9c4b2960-afae-5520-9ee9-1bea42038b13
-- title:
--   Normal Form Relations: normal form model point
-- statement:
--   The Normal Form Relations construction uses the normal form model point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFFinal.lean#L61-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFFinal.lean#L61-L79

import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Definitions.hex_f4.hex_5c.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_ModelPt
import Definitions.hex_4c.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatrixUnitZeroZeroEqInsert
import Definitions.hex_d9.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatBdd
import Definitions.hex_7f.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFModelNFg
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_13.hex_37.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.normal_form_model_point : Formalism.MainStatements.NFTie.NFModelPt := by sorry
