-- Prove2me | Theorems.hex_8c.hex_12.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_model_adm
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.model_adm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:10:36.084074+00:00
-- url     : https://prove2.me/theorems/8c126a97-5d5e-59d6-bcfe-b98a0ba5231b
-- title:
--   Normal Form Relations: model adm
-- statement:
--   The Normal Form Relations construction uses the model adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFFinal.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFFinal.lean#L14-L17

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

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.model_adm {P : M.Par} (hP : P.OK) {l0 : ℕ} (h1 : 1 ≤ l0) (h2 : l0 ≤ P.k) {w : List C.Letter}
    (hw : KB.CutWord P l0 w) : admitted (MA.startM P (MA.DQ P) l0) (D.positionted w) := by sorry
