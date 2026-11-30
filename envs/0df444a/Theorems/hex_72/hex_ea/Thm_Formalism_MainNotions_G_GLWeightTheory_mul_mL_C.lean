-- Prove2me | Theorems.hex_72.hex_ea.Thm_Formalism_MainNotions_G_GLWeightTheory_mul_mL_C
-- name    : Formalism.MainNotions.G.GLWeightTheory.mul_mL_C
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:10:01.893578+00:00
-- url     : https://prove2.me/theorems/72ea17f3-481a-4d3d-bc79-0bbe2b5905d1
-- title:
--   GLWeight Theory: mul m L C
-- statement:
--   The GLWeight Theory construction uses the mul m L C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GenericMatrixEvaluationDet.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GenericMatrixEvaluationDet.lean#L46-L48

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

theorem Formalism.MainNotions.G.GLWeightTheory.mul_mL_C (h : g0 * g0inv = 1) (a : GLCoord R n) :
    mul_mL j h (LaurentPolynomial.C a) = LaurentPolynomial.C (mul_sp j g0 g0inv h a) := by sorry
