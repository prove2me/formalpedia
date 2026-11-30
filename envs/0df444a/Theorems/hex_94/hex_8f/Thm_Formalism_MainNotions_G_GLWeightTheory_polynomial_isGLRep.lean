-- Prove2me | Theorems.hex_94.hex_8f.Thm_Formalism_MainNotions_G_GLWeightTheory_polynomial_isGLRep
-- name    : Formalism.MainNotions.G.GLWeightTheory.polynomial_isGLRep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:14:57.375816+00:00
-- url     : https://prove2.me/theorems/948f0ed1-ba97-51c3-b6d0-4795e447270c
-- title:
--   GLWeight Theory: polynomial is GLRep
-- statement:
--   The GLWeight Theory construction uses the polynomial is GLRep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolynomialMemWeightSpaceIff.lean#L66-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolynomialMemWeightSpaceIff.lean#L66-L103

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

theorem Formalism.MainNotions.G.GLWeightTheory.polynomial_isGLRep (LL : Letters ι) (S : Set ι) : IsGLRep (glOps K n LL S) := by sorry
