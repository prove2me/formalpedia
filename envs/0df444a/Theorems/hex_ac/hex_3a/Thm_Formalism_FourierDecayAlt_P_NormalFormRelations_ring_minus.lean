-- Prove2me | Theorems.hex_ac.hex_3a.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_ring_minus
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.ring_minus
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:50:21.905064+00:00
-- url     : https://prove2.me/theorems/ac3a61ed-8fe9-5a5c-8403-ab993cfa7eed
-- title:
--   Normal Form Relations: ring minus
-- statement:
--   The Normal Form Relations construction uses the ring minus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L408-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L408-L410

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

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.ring_minus {R : Type} [Ring R] {a l k E x y z : R} (h : a * k = z) (h' : E * a = a * E) :
    a * ((l + E * k) * x + y) = a * (l * x + y) + E * (z * x) := by sorry
