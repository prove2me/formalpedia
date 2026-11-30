-- Prove2me | Theorems.hex_bb.hex_62.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_NFHypA_cl
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.NFHypA.cl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:04:25.087394+00:00
-- url     : https://prove2.me/theorems/bb6220d7-2661-4cca-a1d3-52b8b85f2b0a
-- title:
--   NFHyp A: cl
-- statement:
--   The NFHyp A construction uses the cl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L255-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L255-L256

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

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.NFHypA.cl {b : A} (hb : b ∈ B) {y : A} (hy : y ∈ Subring.closure L.fns) : Commute b y := by sorry
