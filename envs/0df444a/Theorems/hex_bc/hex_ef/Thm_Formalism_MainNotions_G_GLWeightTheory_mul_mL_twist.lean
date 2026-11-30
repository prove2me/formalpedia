-- Prove2me | Theorems.hex_bc.hex_ef.Thm_Formalism_MainNotions_G_GLWeightTheory_mul_mL_twist
-- name    : Formalism.MainNotions.G.GLWeightTheory.mul_mL_twist
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:40:57.102517+00:00
-- url     : https://prove2.me/theorems/bcefb424-fae0-52ec-9996-707917530557
-- title:
--   GLWeight Theory: mul m L twist
-- statement:
--   The GLWeight Theory construction uses the mul m L twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GenericMatrixEvaluationDet.lean#L79-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GenericMatrixEvaluationDet.lean#L79-L89

import Definitions.hex_6b.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EBeta
import Definitions.hex_a4.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationBoundDetPowerFactor
import Definitions.hex_07.hex_0f.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GenericMatrixEvaluationDet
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
variable {R : Type*} [CommRing R] {n : ℕ} {K : Type*} [CommRing K] (j : R →+* K)
  (g0 g0inv : Matrix (Fin n) (Fin n) K)
variable {g0 g0inv}

theorem Formalism.MainNotions.G.GLWeightTheory.mul_mL_twist (h : g0 * g0inv = 1) (i : Fin n) (k : ℤ) :
    (mul_mL j h).mapMatrix (twistMat R n i k) =
      g0.map LaurentPolynomial.C * Matrix.diagonal (fun a => if a = i then LaurentPolynomial.T k else 1) *
        g0inv.map LaurentPolynomial.C := by sorry
