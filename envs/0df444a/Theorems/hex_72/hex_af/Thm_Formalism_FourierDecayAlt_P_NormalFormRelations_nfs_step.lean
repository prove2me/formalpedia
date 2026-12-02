-- Prove2me | Theorems.hex_72.hex_af.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_nfs_step
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.nfs_step
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:50:20.16217+00:00
-- url     : https://prove2.me/theorems/72af7019-05e8-5f35-915d-c8f13c185d35
-- title:
--   Normal Form Relations: nfs step
-- statement:
--   The Normal Form Relations construction uses the nfs step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L293-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L293-L299

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ}
variable {L : LevelData A r} {st : Start A} {B K : Subalgebra ℂ A} (H : NFHypA L st B K)
include H

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.nfs_step {n : ℕ} {x y : A} (hx : x ∈ NFs L B L.Di 1) (hy : y ∈ NFs L B (L.Di ^ n) n) :
    x * y ∈ NFs L B (L.Di ^ (n + 1)) (n + 1) := by sorry
