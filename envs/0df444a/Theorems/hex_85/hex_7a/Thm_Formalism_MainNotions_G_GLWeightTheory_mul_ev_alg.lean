-- Prove2me | Theorems.hex_85.hex_7a.Thm_Formalism_MainNotions_G_GLWeightTheory_mul_ev_alg
-- name    : Formalism.MainNotions.G.GLWeightTheory.mul_ev_alg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T09:33:46.821864+00:00
-- url     : https://prove2.me/theorems/857abab7-9385-45cd-9501-aba573d0f3ef
-- title:
--   GLWeight Theory: mul ev alg
-- statement:
--   The GLWeight Theory construction uses the mul ev alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IdentityEvaluationGenericMatrix.lean#L70-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IdentityEvaluationGenericMatrix.lean#L70-L75

import Definitions.hex_82.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MulLaurentSup
import Definitions.hex_81.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IdentityEvaluationGenericMatrix
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.mul_ev_alg (R : Type*) [CommRing R] (n : ℕ) (a : MvPolynomial (Fin n × Fin n) R) :
    mul_ev R n (algebraMap _ (GLCoord R n) a) = identityEvaluation R n a := by sorry
