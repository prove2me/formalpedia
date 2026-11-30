-- Prove2me | Theorems.hex_c9.hex_fb.Thm_Formalism_MainNotions_Inhab_resChar_mem
-- name    : Formalism.MainNotions.Inhab.resChar_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:40:01.479731+00:00
-- url     : https://prove2.me/theorems/c9fb1141-9e46-486d-9fc8-a66cf9e83ad8
-- title:
--   Inhab: res Char mem
-- statement:
--   The Inhab construction uses the res Char mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraVal.lean#L122-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraVal.lean#L122-L144

import Definitions.hex_f5.hex_71.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNch
import Definitions.hex_74.hex_1b.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions NumberField IsDedekindDomain IsLocalRing
variable (D : D7)

theorem Formalism.MainNotions.Inhab.resChar_mem (w : D.what₂.places.Pl) : ((D.what₂.places.resChar w : ℕ) : 𝓞 D.what₂.LL) ∈ (D.plEq w).asIdeal := by sorry
