-- Prove2me | Theorems.hex_a5.hex_78.Thm_KStar_Selmer_exists_form_ne_zero
-- name    : KStar.Selmer.exists_form_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:10:34.942461+00:00
-- url     : https://prove2.me/theorems/a578db57-3ec4-5c00-b365-00e4d47765de
-- title:
--   Selmer: exists form ne zero
-- statement:
--   The Selmer construction uses the exists form ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/ZModInj.lean#L70-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/ZModInj.lean#L70-L93

import Definitions.hex_7f.hex_cc.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_H1cEqH1
import Definitions.hex_49.hex_2c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_ZModInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Selmer
open Matrix Module
variable {N : ℕ} [NeZero N] {M M' : Type*} [AddCommGroup M] [Module (ZMod N) M] [AddCommGroup M']
  [Module (ZMod N) M']

theorem KStar.Selmer.exists_form_ne_zero (I : Submodule (ZMod N) M) {z : M} (hz : z ∉ I) :
    ∃ f : M →ₗ[ZMod N] ZMod N, (∀ x ∈ I, f x = 0) ∧ f z ≠ 0 := by sorry
