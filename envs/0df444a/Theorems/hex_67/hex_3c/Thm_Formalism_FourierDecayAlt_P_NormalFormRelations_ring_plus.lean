-- Prove2me | Theorems.hex_67.hex_3c.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_ring_plus
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.ring_plus
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:52:00.599637+00:00
-- url     : https://prove2.me/theorems/673cec32-d4f1-42ad-bc43-2530c11cff1a
-- title:
--   Normal Form Relations: ring plus
-- statement:
--   The Normal Form Relations construction uses the ring plus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L404-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L404-L406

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

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.ring_plus {R : Type} [Ring R] {a l k E x y z : R} (h : a * k = z) (h' : E * z = z * E) :
    a * ((l + k * E) * x + y) = a * (l * x + y) + E * (z * x) := by sorry
