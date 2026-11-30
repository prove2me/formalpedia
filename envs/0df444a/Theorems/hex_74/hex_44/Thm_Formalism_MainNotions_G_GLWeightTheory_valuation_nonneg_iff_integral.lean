-- Prove2me | Theorems.hex_74.hex_44.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_nonneg_iff_integral
-- name    : Formalism.MainNotions.G.GLWeightTheory.valuation_nonneg_iff_integral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T09:06:24.373241+00:00
-- url     : https://prove2.me/theorems/7444fcbb-ccf4-4856-90d1-fe5aa2247b82
-- title:
--   GLWeight Theory: valuation nonneg iff integral
-- statement:
--   The GLWeight Theory construction uses the valuation nonneg iff integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ValuationNonnegIffIntegral.lean#L242-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ValuationNonnegIffIntegral.lean#L242-L266

import Definitions.hex_b6.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FockLatticeFiniteSpanning
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.G.GLWeightTheory.valuation_nonneg_iff_integral {p : ℕ} (S : UniformizedDVR p O) (x : KK O) :
    0 ≤ vK p x ↔ ∃ o : O, x = algebraMap O (KK O) o := by sorry
