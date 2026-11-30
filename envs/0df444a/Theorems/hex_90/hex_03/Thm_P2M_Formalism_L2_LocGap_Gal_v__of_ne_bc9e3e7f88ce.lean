-- Prove2me | Theorems.hex_90.hex_03.Thm_P2M_Formalism_L2_LocGap_Gal_v__of_ne_bc9e3e7f88ce
-- name    : P2M_Formalism_L2_LocGap_Gal_v__of_ne_bc9e3e7f88ce
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:27:44.176365+00:00
-- url     : https://prove2.me/theorems/9003445e-4c0d-44cc-bb1d-b6b5140f0eda
-- title:
--   P2 M Formalism L2 Loc Gap Gal v  of ne bc9e3e7f88ce: P2 M Formalism L2 Loc Gap Gal v  of ne bc9e3e7f88ce
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal v  of ne bc9e3e7f88ce construction uses the P2 M Formalism L2 Loc Gap Gal v  of ne bc9e3e7f88ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormLeOneIffIsIntegral.lean#L90-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/NormLeOneIffIsIntegral.lean#L90-L90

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

theorem P2M_Formalism_L2_LocGap_Gal_v__of_ne_bc9e3e7f88ce {x : Om l} (hx : x ≠ 0) : vΩ l x = (vq x : WithTop ℚ) := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«vΩ_of_ne» := P2M_Formalism_L2_LocGap_Gal_v__of_ne_bc9e3e7f88ce
