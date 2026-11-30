-- Prove2me | Theorems.hex_ac.hex_56.Thm_P2M_Formalism_L2_LocGap_Gal_v__apply_c42f8599407d
-- name    : P2M_Formalism_L2_LocGap_Gal_v__apply_c42f8599407d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:27:44.806832+00:00
-- url     : https://prove2.me/theorems/ac56f12e-5d0c-53c4-ba13-bc138de5c3ae
-- title:
--   P2 M Formalism L2 Loc Gap Gal v  apply c42f8599407d: P2 M Formalism L2 Loc Gap Gal v  apply c42f8599407d
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal v  apply c42f8599407d construction uses the P2 M Formalism L2 Loc Gap Gal v  apply c42f8599407d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormLeOneIffIsIntegral.lean#L88-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormLeOneIffIsIntegral.lean#L88-L88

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

theorem P2M_Formalism_L2_LocGap_Gal_v__apply_c42f8599407d (x : Om l) : vΩ l x = vfun x := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«vΩ_apply» := P2M_Formalism_L2_LocGap_Gal_v__apply_c42f8599407d
