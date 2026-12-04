-- Prove2me | Theorems.hex_b0.hex_85.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_loc_nfs
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.loc_nfs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:09:50.21307+00:00
-- url     : https://prove2.me/theorems/b085fb38-0bc0-5167-afed-f56d86ed7a93
-- title:
--   Normal Form Relations: loc nfs
-- statement:
--   The Normal Form Relations construction uses the loc nfs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/ModelLoc.lean#L168-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/ModelLoc.lean#L168-L174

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
variable {L : LevelData (MA.A P (MA.DQ P)) P.r}

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.loc_nfs (hM : MA.IsModelLevel P (MA.DQ P) L) {n : ℕ} {x : MA.A P (MA.DQ P)}
    (hx : x ∈ NFs L (BB P L) (L.Di ^ n) n) : x ∈ locAlg P := by sorry
