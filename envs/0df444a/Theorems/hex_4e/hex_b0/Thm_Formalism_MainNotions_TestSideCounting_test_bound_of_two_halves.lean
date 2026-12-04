-- Prove2me | Theorems.hex_4e.hex_b0.Thm_Formalism_MainNotions_TestSideCounting_test_bound_of_two_halves
-- name    : Formalism.MainNotions.TestSideCounting.test_bound_of_two_halves
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:31:03.394708+00:00
-- url     : https://prove2.me/theorems/4eb01d5b-8053-50c3-91fd-39a1e1d065c3
-- title:
--   Test Side Counting: test bound of two halves
-- statement:
--   The Test Side Counting construction uses the test bound of two halves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/TestSideExplicitIdentification.lean#L149-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/TestSideExplicitIdentification.lean#L149-L199

import Definitions.hex_1d.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_PrimStep
import Definitions.hex_a5.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideExplicitIdentification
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

theorem Formalism.MainNotions.TestSideCounting.test_bound_of_two_halves (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 : ℝ)
    (hCl : RestCloudB D CLa Ck Crk Cdeg) (hFl : RestFlat D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18) :
    RemainingInputsAfter D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 := by sorry
