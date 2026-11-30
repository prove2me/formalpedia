-- Prove2me | Theorems.hex_9d.hex_e1.Thm_Formalism_MainNotions_flipOneThree_Pf_ClosedA_mono
-- name    : Formalism.MainNotions.flipOneThree.Pf.ClosedA.mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:47:37.001488+00:00
-- url     : https://prove2.me/theorems/9de1a0d2-9104-5b48-ad0a-c74f05a0b6c7
-- title:
--   Closed A: mono
-- statement:
--   The Closed A construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/TheoremIFamilyOfClosedForm.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/TheoremIFamilyOfClosedForm.lean#L7-L17

import Definitions.hex_03.hex_2e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TheoremIOfLatticeFunctorComparison
import Definitions.hex_81.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TheoremIFamilyOfClosedForm
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.ClosedA.mono {P Q : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (h : ClosedA P)
    (hPQ : ∀ a b c d e f g i j k, P a b c d e f g i j k → Q a b c d e f g i j k) : ClosedA Q := by sorry
