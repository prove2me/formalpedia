-- Prove2me | Theorems.hex_89.hex_4f.Thm_Formalism_MainNotions_TestSideCounting_cntSpec
-- name    : Formalism.MainNotions.TestSideCounting.cntSpec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T14:27:48.837715+00:00
-- url     : https://prove2.me/theorems/894ff03c-32c2-5b2a-8b4f-3ba70467b360
-- title:
--   Test Side Counting: cnt Spec
-- statement:
--   The Test Side Counting construction uses the cnt Spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/TestSideCounting.lean#L242-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/TestSideCounting.lean#L242-L253

import Definitions.hex_93.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_IsMultiHom
import Definitions.hex_27.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideCounting
import Theorems.hex_90.hex_1d.Thm_Formalism_L2_G_Model_card_SSZ
import Theorems.hex_e3.hex_b8.Thm_Formalism_L2_G_Model_card_ssIdx
import Theorems.hex_31.hex_3c.Thm_Formalism_L2_G_Model_intl_zero
import Theorems.hex_cb.hex_02.Thm_Formalism_L2_G_Model_weylQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.GelfandTsetlinBases Formalism.CountingSumsFrames
open Formalism.L2.G.Model (Intl SSZ intl_zero card_SSZ card_ssIdx weylQ)

theorem Formalism.MainNotions.TestSideCounting.cntSpec : CntSpec := by sorry
