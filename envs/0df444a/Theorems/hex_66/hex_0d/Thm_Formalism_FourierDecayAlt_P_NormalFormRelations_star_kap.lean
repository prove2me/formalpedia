-- Prove2me | Theorems.hex_66.hex_0d.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_star_kap
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.star_kap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:02:24.418609+00:00
-- url     : https://prove2.me/theorems/660d0982-facc-5633-b391-4b5a174e1d7d
-- title:
--   Normal Form Relations: star kap
-- statement:
--   The Normal Form Relations construction uses the star kap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L136-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NFModel.lean#L136-L140

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Theorems.hex_c5.hex_a3.Thm_Formalism_FourierDecayAlt_P_Mx6_star_kap
import Theorems.hex_80.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx8_star_kap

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

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.star_kap (g : M.Ty P → ℂ) : star (MA.kap P (MA.DQ P) g) = MA.kap P (MA.DQ P) (star g) := by sorry
