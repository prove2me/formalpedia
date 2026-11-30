-- Prove2me | Theorems.hex_7f.hex_4d.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_vector_monomial_weight
-- name    : Formalism.MainNotions.G.GLWeightTheory.weight_vector_monomial_weight
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:14:58.154501+00:00
-- url     : https://prove2.me/theorems/7f4d6fbd-975e-5d9a-b466-8ee46538fdcd
-- title:
--   GLWeight Theory: weight vector monomial weight
-- statement:
--   The GLWeight Theory construction uses the weight vector monomial weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolynomialMemWeightSpaceIff.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolynomialMemWeightSpaceIff.lean#L51-L58

import Definitions.hex_2d.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GlOperatorPreservesMultidegree
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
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
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.MainNotions.G.GLWeightTheory.weight_vector_monomial_weight [CharZero K] (LL : Letters ι) (S : Set ι) (mu : Fin n → ℤ) (F : MvPolynomial (ι × Fin n) K)
    (hF : F ∈ weightSp (glOps K n LL S) mu) (m : ι × Fin n →₀ ℕ) (hm : m ∈ F.support) : wtS LL S m = mu := by sorry
