-- Prove2me | Theorems.hex_5f.hex_84.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_red_surj
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.red_surj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:51:54.336351+00:00
-- url     : https://prove2.me/theorems/5f841232-4960-5017-9724-7f21c70fc27d
-- title:
--   Cnt: red surj
-- statement:
--   The Cnt construction uses the red surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SmulMemLatOf.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SmulMemLatOf.lean#L23-L26

import Definitions.hex_3f.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IsLatticeBetween
import Definitions.hex_37.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulMemLatOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq F : Type} [CommRing W] [Field Qq] [Algebra W Qq] [Field F] [Algebra W F] {n : ℕ}
variable {π : W}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.red_surj (h : Res π F) : Function.Surjective (red (W := W) F n) := by sorry
