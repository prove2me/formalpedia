-- Prove2me | Theorems.hex_b8.hex_8d.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_loc_diag_smul
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.loc_diag_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:28:48.638397+00:00
-- url     : https://prove2.me/theorems/b88d00a9-03a8-53fe-b8d1-c45d4c0ec9a7
-- title:
--   Normal Form Relations: loc diag smul
-- statement:
--   The Normal Form Relations construction uses the loc diag smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/ModelLoc.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/ModelLoc.lean#L61-L69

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

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.loc_diag_smul (a : M.Ty P → ℂ) (x y : (MA.DQ P).Pr) (hx : MA.sc P (MA.DQ P) x ∈ locAlg P)
    (hy : MA.sc P (MA.DQ P) y ∈ locAlg P) : (Matrix.diagonal fun π => x + a π • y) ∈ locAlg P := by sorry
