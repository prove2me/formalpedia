-- Prove2me | Theorems.hex_ba.hex_18.Thm_P2M_Formalism_L2_LocGap_Gal_zero_le_v__iff_b2731d2b59af
-- name    : P2M_Formalism_L2_LocGap_Gal_zero_le_v__iff_b2731d2b59af
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:54:41.08208+00:00
-- url     : https://prove2.me/theorems/ba181329-27fc-4d7f-8e7f-f91326198d8b
-- title:
--   P2 M Formalism L2 Loc Gap Gal zero le v  iff b2731d2b59af: P2 M Formalism L2 Loc Gap Gal zero le v  iff b2731d2b59af
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal zero le v  iff b2731d2b59af construction uses the P2 M Formalism L2 Loc Gap Gal zero le v  iff b2731d2b59af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormLeOneIffIsIntegral.lean#L127-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormLeOneIffIsIntegral.lean#L127-L129

import Mathlib
import Definitions.hex_fa.hex_4c.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormSubToZModPowVal
import Definitions.hex_8c.hex_91.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormLeOneIffIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial
open scoped Classical
variable {l : ℕ} [Fact l.Prime]

theorem P2M_Formalism_L2_LocGap_Gal_zero_le_v__iff_b2731d2b59af (x : Om l) : 0 ≤ vΩ l x ↔ ‖x‖ ≤ 1 := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«zero_le_vΩ_iff» := P2M_Formalism_L2_LocGap_Gal_zero_le_v__iff_b2731d2b59af
