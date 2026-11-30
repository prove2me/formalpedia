-- Prove2me | Theorems.hex_d1.hex_8d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_m_ge
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nd_m_ge
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:45:16.477325+00:00
-- url     : https://prove2.me/theorems/d18d7c7b-aa6c-5621-9977-80ac2f8bb0b7
-- title:
--   Pf: nd m ge
-- statement:
--   The Pf construction uses the nd m ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NdBNonneg.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NdBNonneg.lean#L38-L39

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nd_m_ge : (2 : ℝ) ≤ (D.R.m : ℝ) := by sorry
