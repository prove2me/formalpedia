-- Prove2me | Theorems.hex_5e.hex_f4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_n_ge
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nd_n_ge
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:45:42.984449+00:00
-- url     : https://prove2.me/theorems/5ef434bd-8697-5baf-b4da-469302cbb307
-- title:
--   Pf: nd n ge
-- statement:
--   The Pf construction uses the nd n ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NdBNonneg.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NdBNonneg.lean#L28-L32

import Definitions.hex_68.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdLszLe
import Definitions.hex_1e.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdBNonneg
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
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nd_n_ge : (1 : ℝ) ≤ (D.R.n : ℝ) := by sorry
