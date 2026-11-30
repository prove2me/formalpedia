-- Prove2me | Theorems.hex_b6.hex_4f.Thm_KStar_Cstarloc_unitForm_apply
-- name    : KStar.Cstarloc.unitForm_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:29:50.584883+00:00
-- url     : https://prove2.me/theorems/b64fdcfd-aff4-42ce-a4c9-045e1ce6a415
-- title:
--   Cstarloc: unit Form apply
-- statement:
--   The Cstarloc construction uses the unit Form apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/UnimodularGram/StarRingOfInvolution.lean#L48-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/UnimodularGram/StarRingOfInvolution.lean#L48-L48

import Mathlib
import Definitions.hex_ed.hex_17.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_UnimodularGram_StarRingOfInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Cstarloc
variable {R : Type*} [CommRing R] [StarRing R] {M : Type*} [AddCommGroup M] [Module R M]

theorem KStar.Cstarloc.unitForm_apply (p q : R) : unitForm R p q = p * star q := by sorry

attribute [defeq] KStar.Cstarloc.unitForm_apply
