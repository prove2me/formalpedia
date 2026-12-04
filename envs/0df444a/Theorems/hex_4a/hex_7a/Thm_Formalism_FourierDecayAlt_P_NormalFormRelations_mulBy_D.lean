-- Prove2me | Theorems.hex_4a.hex_7a.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_mulBy_D
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.mulBy_D
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:50:19.997941+00:00
-- url     : https://prove2.me/theorems/4a7a5785-bb63-5960-9cbd-43cb67b673fb
-- title:
--   Normal Form Relations: mul By D
-- statement:
--   The Normal Form Relations construction uses the mul By D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L351-L382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L351-L382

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

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.mulBy_D (hM : MA.IsModelLevel P (MA.DQ P) L) : MulBy L.D (fun q => (∏ l, q.1.1 l) * q.1.2) ∧
    MulBy L.G fun q => ((MA.Gq P q : ℝ) : ℂ) := by sorry
