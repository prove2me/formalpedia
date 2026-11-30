-- Prove2me | Theorems.hex_a6.hex_83.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_mulVec_cancel
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.mulVec_cancel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:20:47.724418+00:00
-- url     : https://prove2.me/theorems/a68348c0-4164-5676-8038-23931675c65f
-- title:
--   Cnt: mul Vec cancel
-- statement:
--   The Cnt construction uses the mul Vec cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/IsLatticeBetween.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/IsLatticeBetween.lean#L72-L75

import Definitions.hex_90.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_CountLoc
import Definitions.hex_3f.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IsLatticeBetween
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
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {n : ℕ}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.mulVec_cancel (g : Matrix (Fin n) (Fin n) Qq) (hg : IsUnit g.det) {u v : Fin n → Qq}
    (h : g.mulVec u = g.mulVec v) : u = v := by sorry
