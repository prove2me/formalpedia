-- Prove2me | Theorems.hex_77.hex_36.Thm_Formalism_MainNotions_Proposition5Numerics_binomCombF_onFinset
-- name    : Formalism.MainNotions.Proposition5Numerics.binomCombF_onFinset
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T10:46:06.752604+00:00
-- url     : https://prove2.me/theorems/77363f74-8ba6-5bdf-98b8-39c2580eac84
-- title:
--   Proposition5 Numerics: binom Comb F on Finset
-- statement:
--   The Proposition5 Numerics construction uses the binom Comb F on Finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/BinomCombFOnFinset.lean#L108-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/BinomCombFOnFinset.lean#L108-L142

import Definitions.hex_b8.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DigAbs
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_99.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_BinomCombFOnFinset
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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.Joints Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.Proposition5Numerics.binomCombF_onFinset {σ : Type} [Fintype σ] (T : Finset (σ → ℕ)) (o : (σ → ℕ) → O) :
    ∃ lam : (σ →₀ ℕ) →₀ O, (∀ m ∈ lam.support, (⇑m : σ → ℕ) ∈ T) ∧
      ∀ be : σ →₀ ℕ, binomCombF (K := KK O) lam be =
        ∑ j ∈ T, algebraMap O (KK O) (o j) * ∏ k, (((be k).choose (j k) : ℕ) : KK O) := by sorry
