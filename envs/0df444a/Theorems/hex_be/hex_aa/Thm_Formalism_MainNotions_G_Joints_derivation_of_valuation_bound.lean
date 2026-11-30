-- Prove2me | Theorems.hex_be.hex_aa.Thm_Formalism_MainNotions_G_Joints_derivation_of_valuation_bound
-- name    : Formalism.MainNotions.G.Joints.derivation_of_valuation_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:44:21.306142+00:00
-- url     : https://prove2.me/theorems/beaa52ca-156e-5a71-8343-29145a4b5edd
-- title:
--   Joints: derivation of valuation bound
-- statement:
--   The Joints construction uses the derivation of valuation bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L432-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L432-L438

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.derivation_of_valuation_bound (D : Formalism.BasicNotions.D7) (h : Formalism.MainNotions.CovariantDegrees.DerivativeDigitExpansion D)
    (hvk : ∀ (p : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], UniformizedDVR p O →
      ∀ (c : ℕ) (o : O), geQ (vK p ((p : KK O) ^ c * algebraMap O (KK O) o)) (c : ℝ)) :
    Formalism.MainNotions.PlaneGramData.adm6 D := by sorry
