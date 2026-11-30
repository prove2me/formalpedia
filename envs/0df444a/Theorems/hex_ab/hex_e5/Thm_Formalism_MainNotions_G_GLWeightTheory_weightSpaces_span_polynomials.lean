-- Prove2me | Theorems.hex_ab.hex_e5.Thm_Formalism_MainNotions_G_GLWeightTheory_weightSpaces_span_polynomials
-- name    : Formalism.MainNotions.G.GLWeightTheory.weightSpaces_span_polynomials
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:32:48.469542+00:00
-- url     : https://prove2.me/theorems/abe5d633-383a-5c75-9675-1ff6964c3dc7
-- title:
--   GLWeight Theory: weight Spaces span polynomials
-- statement:
--   The GLWeight Theory construction uses the weight Spaces span polynomials property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L174-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L174-L179

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectionCommutesOperators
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
variable {R : Type} [Field R] [CharZero R] {ι : Type} [Fintype ι] (LL : Letters ι) {n : ℕ} (S : Set ι)

theorem Formalism.MainNotions.G.GLWeightTheory.weightSpaces_span_polynomials (hWt : MonomialsAreWeightVectors) : (⨆ mu, weightSp (glOps R n LL S) mu) = ⊤ := by sorry
