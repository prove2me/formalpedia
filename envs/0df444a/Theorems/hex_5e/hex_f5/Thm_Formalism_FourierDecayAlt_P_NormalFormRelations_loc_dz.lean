-- Prove2me | Theorems.hex_5e.hex_f5.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_loc_dz
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.loc_dz
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:28:53.894793+00:00
-- url     : https://prove2.me/theorems/5ef58ea0-03e2-5aed-93d7-accb12c6f51b
-- title:
--   Normal Form Relations: loc dz
-- statement:
--   The Normal Form Relations construction uses the loc dz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/ModelLoc.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/ModelLoc.lean#L74-L78

import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Definitions.hex_5d.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_ModelLoc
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
variable {P : M.Par}

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.loc_dz (g : MA.SmQ P.r P.TT) (v : M.Var P.r) (Z : (MA.DQ P).Op) :
    MA.sc P (MA.DQ P) ((MA.DQ P).mkP ((MA.DQ P).mulOp g * (MA.DQ P).ev v) Z) ∈ locAlg P := by sorry
