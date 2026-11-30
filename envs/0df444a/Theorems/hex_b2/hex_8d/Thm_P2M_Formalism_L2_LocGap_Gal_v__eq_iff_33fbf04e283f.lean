-- Prove2me | Theorems.hex_b2.hex_8d.Thm_P2M_Formalism_L2_LocGap_Gal_v__eq_iff_33fbf04e283f
-- name    : P2M_Formalism_L2_LocGap_Gal_v__eq_iff_33fbf04e283f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:24:26.78046+00:00
-- url     : https://prove2.me/theorems/b28dd2a9-be49-47cb-a203-9eb54225a1d8
-- title:
--   P2 M Formalism L2 Loc Gap Gal v  eq iff 33fbf04e283f: P2 M Formalism L2 Loc Gap Gal v  eq iff 33fbf04e283f
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal v  eq iff 33fbf04e283f construction uses the P2 M Formalism L2 Loc Gap Gal v  eq iff 33fbf04e283f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormLeOneIffIsIntegral.lean#L101-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormLeOneIffIsIntegral.lean#L101-L115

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

theorem P2M_Formalism_L2_LocGap_Gal_v__eq_iff_33fbf04e283f (q : ℚ) (x : Om l) : vΩ l x = (q : WithTop ℚ) ↔ ‖x‖ = (l : ℝ) ^ (-(q : ℝ)) := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«vΩ_eq_iff» := P2M_Formalism_L2_LocGap_Gal_v__eq_iff_33fbf04e283f
