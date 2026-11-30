-- Prove2me | Theorems.hex_cb.hex_1b.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_loc_fn
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.loc_fn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:38:13.142967+00:00
-- url     : https://prove2.me/theorems/cb1b193b-196a-5b25-8fe0-331d1abb8ae8
-- title:
--   Normal Form Relations: loc fn
-- statement:
--   The Normal Form Relations construction uses the loc fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/ModelLoc.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/ModelLoc.lean#L42-L43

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

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.loc_fn (g gb : MA.SmQ P.r P.TT) : MA.sc P (MA.DQ P) ((MA.DQ P).fnP g gb) ∈ locAlg P := by sorry
