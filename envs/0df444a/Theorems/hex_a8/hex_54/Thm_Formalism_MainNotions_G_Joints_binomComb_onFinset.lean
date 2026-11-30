-- Prove2me | Theorems.hex_a8.hex_54.Thm_Formalism_MainNotions_G_Joints_binomComb_onFinset
-- name    : Formalism.MainNotions.G.Joints.binomComb_onFinset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:43:28.676043+00:00
-- url     : https://prove2.me/theorems/a8545b9a-da22-59f9-980a-fc1ade79ece5
-- title:
--   Joints: binom Comb on Finset
-- statement:
--   The Joints construction uses the binom Comb on Finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L214-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L214-L227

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
open Formalism.MainNotions.G MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.G.Joints.binomComb_onFinset {r : ℕ} (T : Finset (Fin r → ℕ)) (o : (Fin r → ℕ) → O) :
    ∃ lam : (Fin r → ℕ) →₀ O, lam.support ⊆ T ∧
      ∀ be : Fin r → ℕ, Formalism.MainNotions.PlaneGramData.binomComb (K := KK O) lam be =
        ∑ m ∈ T, algebraMap O (KK O) (o m) * ∏ a, (((be a).choose (m a) : ℕ) : KK O) := by sorry
