-- Prove2me | Theorems.hex_d8.hex_38.Thm_UpperTheory_V_Stick_sg_apply
-- name    : UpperTheory.V.Stick.sg_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:35.918749+00:00
-- url     : https://prove2.me/theorems/d83852b1-f1ee-4c43-a7ee-5f0368f868fb
-- title:
--   Stick: sg apply
-- statement:
--   The Stick construction uses the sg apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/StickelbergerTheorem/StickelbergerAt.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/StickelbergerTheorem/StickelbergerAt.lean#L45-L46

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

theorem UpperTheory.V.Stick.sg_apply (b : (ZMod M)ˣ) {x : K} (hx : x ^ M = 1) : sg M K b x = x ^ (b : ZMod M).val := by sorry
