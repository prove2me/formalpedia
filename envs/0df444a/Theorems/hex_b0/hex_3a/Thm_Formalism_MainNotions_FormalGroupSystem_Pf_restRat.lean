-- Prove2me | Theorems.hex_b0.hex_3a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_restRat
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.restRat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:31:08.623218+00:00
-- url     : https://prove2.me/theorems/b03a1888-deb7-45fa-be5c-dfefd2d934c3
-- title:
--   Pf: rest Rat
-- statement:
--   The Pf construction uses the rest Rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TsumRatTail.lean#L146-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TsumRatTail.lean#L146-L149

import Definitions.hex_51.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AuxUOfFirstTheoremPlaceBound
import Definitions.hex_59.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TsumRatTail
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
open Formalism.MainNotions.G Formalism.BasicNotions Finset

theorem Formalism.MainNotions.FormalGroupSystem.Pf.restRat {p : ℕ} [Fact p.Prime] (X : Sys p) : RatCondition X := by sorry
