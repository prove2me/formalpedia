-- Prove2me | Theorems.hex_96.hex_12.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_model_hyp
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.model_hyp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:28:58.421135+00:00
-- url     : https://prove2.me/theorems/9612de08-727d-5dc3-9a83-caa94299c05b
-- title:
--   Normal Form Relations: model hyp
-- statement:
--   The Normal Form Relations construction uses the model hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L174-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L174-L265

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

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.model_hyp (hHB : JDHatBdd) (hTT : 0 ≤ P.TT) (hM : MA.IsModelLevel P (MA.DQ P) L) (hS : IsStarLevel L)
    (l0 : ℕ) : NFHypA L (MA.startM P (MA.DQ P) l0) (BB P L) (MA.kap P (MA.DQ P)).range := by sorry
