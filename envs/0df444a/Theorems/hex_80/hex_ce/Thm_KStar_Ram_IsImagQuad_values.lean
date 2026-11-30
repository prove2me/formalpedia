-- Prove2me | Theorems.hex_80.hex_ce.Thm_KStar_Ram_IsImagQuad_values
-- name    : KStar.Ram.IsImagQuad.values
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:41:50.144453+00:00
-- url     : https://prove2.me/theorems/80ce1ba7-b557-5610-9b2a-424cd5ff430f
-- title:
--   Is Imag Quad: values
-- statement:
--   The Is Imag Quad construction uses the values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/QuadraticCharacterLegendreSymbol.lean#L82-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/QuadraticCharacterLegendreSymbol.lean#L82-L106

import Definitions.hex_90.hex_b1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CondDvd
import Definitions.hex_01.hex_b0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Average
import Definitions.hex_f3.hex_02.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_QuadraticCharacterLegendreSymbol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N]

theorem KStar.Ram.IsImagQuad.values {d q₁ : ℕ} (hd : d.Prime) (hq : q₁.Prime) (hd8 : d % 8 = 7)
    (hq8 : q₁ % 8 = 3) {ch ps : DirichletCharacter ℂ N} (hch : IsImagQuad ch d)
    (hps : IsImagQuad ps q₁) :
    SplitsFor 2 ch ∧ ps.primitiveCharacter ((2 : ℕ) : ZMod ps.conductor) = -1 ∧
      (SplitsFor q₁ ch → ps.primitiveCharacter (d : ZMod ps.conductor) = -1) := by sorry
