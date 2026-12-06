-- Prove2me | Theorems.hex_83.hex_c7.Thm_Formalism_MainNotions_TestSideCounting_rest6a
-- name    : Formalism.MainNotions.TestSideCounting.rest6a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:35:04.655253+00:00
-- url     : https://prove2.me/theorems/83c73353-5a88-5bd4-84d3-0278fd273eb5
-- title:
--   Test Side Counting: rest6a
-- statement:
--   The Test Side Counting construction uses the rest6a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/PrimStep.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/PrimStep.lean#L11-L12

import Definitions.hex_65.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TheoremIIClosedOfTestBound
import Definitions.hex_cc.hex_ba.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TransStep
import Definitions.hex_0f.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstSPtrue
import Definitions.hex_1d.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_PrimStep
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
open Formalism.MainNotions.Pf14

theorem Formalism.MainNotions.TestSideCounting.rest6a (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) : SourcePrimitiveIntegrality D CLa Ck Crk Cdeg := by sorry
