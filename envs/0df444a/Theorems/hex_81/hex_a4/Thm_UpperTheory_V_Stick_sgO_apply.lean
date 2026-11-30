-- Prove2me | Theorems.hex_81.hex_a4.Thm_UpperTheory_V_Stick_sgO_apply
-- name    : UpperTheory.V.Stick.sgO_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:19:01.448207+00:00
-- url     : https://prove2.me/theorems/81a4d942-f270-4f07-939e-6b52463bd4c4
-- title:
--   Stick: sg O apply
-- statement:
--   The Stick construction uses the sg O apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/StickelbergerTheorem/StickelbergerAt.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/StickelbergerTheorem/StickelbergerAt.lean#L50-L52

import Mathlib
import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain UpperTheory.V.Kum
open UpperTheory UpperTheory.V UpperTheory.V.Stick
variable (M : ℕ) [NeZero M] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]

theorem UpperTheory.V.Stick.sgO_apply (b : (ZMod M)ˣ) {x : 𝓞 K} (hx : x ^ M = 1) : sgO M K b x = x ^ (b : ZMod M).val := by sorry
