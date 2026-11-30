-- Prove2me | Theorems.hex_a5.hex_10.Thm_KStar_Selmer_card_dual_of_baer
-- name    : KStar.Selmer.card_dual_of_baer
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:11:45.836473+00:00
-- url     : https://prove2.me/theorems/a510c7c2-0b14-5f89-9447-fb3a0d49e5c2
-- title:
--   Selmer: card dual of baer
-- statement:
--   The Selmer construction uses the card dual of baer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/CardCokernelTransposeEqCardKernel.lean#L100-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/CardCokernelTransposeEqCardKernel.lean#L100-L116

import Definitions.hex_75.hex_8f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_Frobenius
import Definitions.hex_cf.hex_3f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_CardCokernelTransposeEqCardKernel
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
variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [Fintype n]

theorem KStar.Selmer.card_dual_of_baer [Finite R] (hR : Module.Baer R R) (M : Type*) [AddCommGroup M]
    [Module R M] [Finite M] : Nat.card (Module.Dual R M) = Nat.card M := by sorry
