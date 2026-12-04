-- Prove2me | Theorems.hex_80.hex_8c.Thm_Formalism_MainNotions_TestSideCounting_source_integrality_of_substitution
-- name    : Formalism.MainNotions.TestSideCounting.source_integrality_of_substitution
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:35:05.841279+00:00
-- url     : https://prove2.me/theorems/808c9e03-54d7-5041-9127-3f307aeb6d4f
-- title:
--   Test Side Counting: source integrality of substitution
-- statement:
--   The Test Side Counting construction uses the source integrality of substitution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/TheoremIIClosedOfTestBound.lean#L137-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/TheoremIIClosedOfTestBound.lean#L137-L139

import Definitions.hex_86.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestrictedWeightFirstTwoEq
import Definitions.hex_be.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_Imports
import Definitions.hex_65.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TheoremIIClosedOfTestBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
open Formalism.L2.G.Model (Nv)

theorem Formalism.MainNotions.TestSideCounting.source_integrality_of_substitution (hTr : TransStep) (hSub : SubstPol) (C₀ : ℝ) (hC0 : 0 < C₀) (hSP : ∀ C, C₀ ≤ C → SPStep C)
    (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) : SourcePrimitiveIntegrality D CLa Ck Crk Cdeg := by sorry
