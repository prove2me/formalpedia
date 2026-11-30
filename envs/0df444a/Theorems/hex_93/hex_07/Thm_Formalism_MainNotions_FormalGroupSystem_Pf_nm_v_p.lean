-- Prove2me | Theorems.hex_93.hex_07.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nm_v_p
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nm_v_p
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:36:40.184849+00:00
-- url     : https://prove2.me/theorems/9307052d-5ee0-53b5-ad56-3a39357a1b15
-- title:
--   Pf: nm v p
-- statement:
--   The Pf construction uses the nm v p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RationalLowerBounds.lean#L205-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RationalLowerBounds.lean#L205-L220

import Definitions.hex_93.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PrimeCastNeZero
import Definitions.hex_b6.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RationalLowerBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
variable {K : Type*} [Field K] {R : Subring K} {p : ℕ}
variable (R p)
variable {R p}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nm_v_p (h : nm_Hyp R p) : nm_v R p (p : K) = 1 := by sorry
