-- Prove2me | Theorems.hex_5f.hex_c0.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_pK_ne
-- name    : Formalism.MainNotions.flipOneThree.Pf.RS.pK_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:57:09.328266+00:00
-- url     : https://prove2.me/theorems/5fc0cbb4-f012-5d1f-8557-c0479cde0f82
-- title:
--   RS: p K ne
-- statement:
--   The RS construction uses the p K ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudCount.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudCount.lean#L11-L21

import Definitions.hex_f0.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfFintype
import Definitions.hex_9b.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
variable {p n' : ℕ} (R : RS p n') {m : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.RS.pK_ne : (p : R.Kf) ≠ 0 := by sorry
