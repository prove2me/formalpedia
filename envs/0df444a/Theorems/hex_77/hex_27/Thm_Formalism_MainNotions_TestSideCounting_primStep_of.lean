-- Prove2me | Theorems.hex_77.hex_27.Thm_Formalism_MainNotions_TestSideCounting_primStep_of
-- name    : Formalism.MainNotions.TestSideCounting.primStep_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:35:03.410796+00:00
-- url     : https://prove2.me/theorems/77275c1b-b2a5-5e29-9d8c-0518f53dfb28
-- title:
--   Test Side Counting: prim Step of
-- statement:
--   The Test Side Counting construction uses the prim Step of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/TheoremIIClosedOfTestBound.lean#L13-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/TheoremIIClosedOfTestBound.lean#L13-L135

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
set_option maxHeartbeats 1600000

theorem Formalism.MainNotions.TestSideCounting.primStep_of (hTr : TransStep) (hSub : SubstPol) (C CLa : ℝ) (hSP : SPStep C) : PrimStep C CLa := by sorry
