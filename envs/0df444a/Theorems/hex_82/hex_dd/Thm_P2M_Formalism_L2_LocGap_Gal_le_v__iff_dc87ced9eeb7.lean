-- Prove2me | Theorems.hex_82.hex_dd.Thm_P2M_Formalism_L2_LocGap_Gal_le_v__iff_dc87ced9eeb7
-- name    : P2M_Formalism_L2_LocGap_Gal_le_v__iff_dc87ced9eeb7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:24:32.583501+00:00
-- url     : https://prove2.me/theorems/82dd36b1-12d3-4fcd-b4b3-a5775e1545c1
-- title:
--   P2 M Formalism L2 Loc Gap Gal le v  iff dc87ced9eeb7: P2 M Formalism L2 Loc Gap Gal le v  iff dc87ced9eeb7
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal le v  iff dc87ced9eeb7 construction uses the P2 M Formalism L2 Loc Gap Gal le v  iff dc87ced9eeb7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormLeOneIffIsIntegral.lean#L92-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormLeOneIffIsIntegral.lean#L92-L99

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

theorem P2M_Formalism_L2_LocGap_Gal_le_v__iff_dc87ced9eeb7 (q : ℚ) (x : Om l) : (q : WithTop ℚ) ≤ vΩ l x ↔ ‖x‖ ≤ (l : ℝ) ^ (-(q : ℝ)) := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«le_vΩ_iff» := P2M_Formalism_L2_LocGap_Gal_le_v__iff_dc87ced9eeb7
