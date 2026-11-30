-- Prove2me | Theorems.hex_8b.hex_3c.Thm_Formalism_MainNotions_G_GLWeightTheory_monomial_mem_weightSpace
-- name    : Formalism.MainNotions.G.GLWeightTheory.monomial_mem_weightSpace
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:42:05.757624+00:00
-- url     : https://prove2.me/theorems/8b3c2de8-b1ca-52eb-b414-7eb708888c84
-- title:
--   GLWeight Theory: monomial mem weight Space
-- statement:
--   The GLWeight Theory construction uses the monomial mem weight Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolynomialMemWeightSpaceIff.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolynomialMemWeightSpaceIff.lean#L60-L64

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

theorem Formalism.MainNotions.G.GLWeightTheory.monomial_mem_weightSpace (LL : Letters ι) (S : Set ι) (m : ι × Fin n →₀ ℕ) (c : K) :
    monomial m c ∈ weightSp (glOps K n LL S) (wtS LL S m) := by sorry
