-- Prove2me | Theorems.hex_aa.hex_6b.Thm_Formalism_MainNotions_G_GLWeightTheory_monomial_exponent_le_multidegree
-- name    : Formalism.MainNotions.G.GLWeightTheory.monomial_exponent_le_multidegree
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:42:05.685277+00:00
-- url     : https://prove2.me/theorems/aa6b16c0-92a6-5117-ad6f-874ab63bd6ff
-- title:
--   GLWeight Theory: monomial exponent le multidegree
-- statement:
--   The GLWeight Theory construction uses the monomial exponent le multidegree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectorLatticeScaling.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectorLatticeScaling.lean#L11-L12

import Definitions.hex_7c.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorSelfAdjoint
import Definitions.hex_40.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorLatticeScaling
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

theorem Formalism.MainNotions.G.GLWeightTheory.monomial_exponent_le_multidegree {ι : Type*} {n : ℕ} (m : ι × Fin n →₀ ℕ) (l : ι) (a : Fin n) : m (l, a) ≤ multideg m l := by sorry
