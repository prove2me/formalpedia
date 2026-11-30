-- Prove2me | Theorems.hex_ad.hex_df.Thm_Formalism_MainNotions_G_GLWeightTheory_mul_ph_C
-- name    : Formalism.MainNotions.G.GLWeightTheory.mul_ph_C
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:31:12.526054+00:00
-- url     : https://prove2.me/theorems/addf3f6e-56c0-51ce-9d43-a97d2a2567c6
-- title:
--   GLWeight Theory: mul ph C
-- statement:
--   The GLWeight Theory construction uses the mul ph C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IdentityEvaluationGenericMatrix.lean#L87-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IdentityEvaluationGenericMatrix.lean#L87-L90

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

theorem Formalism.MainNotions.G.GLWeightTheory.mul_ph_C (R : Type*) [CommRing R] (n : ℕ) (a : GLCoord R n) :
    mul_ph R n (LaurentPolynomial.C a) = LaurentPolynomial.C (mul_ev R n a) := by sorry
