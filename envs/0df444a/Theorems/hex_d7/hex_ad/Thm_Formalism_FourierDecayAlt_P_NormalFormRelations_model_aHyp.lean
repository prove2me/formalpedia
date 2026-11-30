-- Prove2me | Theorems.hex_d7.hex_ad.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_model_aHyp
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.model_aHyp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:28:58.585614+00:00
-- url     : https://prove2.me/theorems/d7ad62c0-98dd-5bd0-9451-8c3f03bf7209
-- title:
--   Normal Form Relations: model a Hyp
-- statement:
--   The Normal Form Relations construction uses the model a Hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L267-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L267-L285

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (MA.A P (MA.DQ P)) P.r}

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.model_aHyp (hM : MA.IsModelLevel P (MA.DQ P) L) (hS : IsStarLevel L) {l0 : ℕ}
    (hst : IsLevelStart L (MA.startM P (MA.DQ P) l0))
    (hSi : SitesOK (K := ℂ) (MA.startM P (MA.DQ P) l0).QQ (MA.sites P (MA.DQ P))) :
    TL.AHyp L (MA.startM P (MA.DQ P) l0) := by sorry
