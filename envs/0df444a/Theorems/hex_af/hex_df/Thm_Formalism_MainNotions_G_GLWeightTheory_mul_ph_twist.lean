-- Prove2me | Theorems.hex_af.hex_df.Thm_Formalism_MainNotions_G_GLWeightTheory_mul_ph_twist
-- name    : Formalism.MainNotions.G.GLWeightTheory.mul_ph_twist
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:40:59.804415+00:00
-- url     : https://prove2.me/theorems/afdf594e-1744-572d-988a-6b42dabef729
-- title:
--   GLWeight Theory: mul ph twist
-- statement:
--   The GLWeight Theory construction uses the mul ph twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IdentityEvaluationGenericMatrix.lean#L113-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IdentityEvaluationGenericMatrix.lean#L113-L119

import Definitions.hex_82.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MulLaurentSup
import Definitions.hex_81.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IdentityEvaluationGenericMatrix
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

theorem Formalism.MainNotions.G.GLWeightTheory.mul_ph_twist (R : Type*) [CommRing R] (n : ℕ) (j : Fin n) (k : ℤ) :
    (mul_ph R n).mapMatrix (twistMat R n j k) =
      Matrix.diagonal (fun a => if a = j then LaurentPolynomial.T k else 1) := by sorry
