-- Prove2me | Theorems.hex_6e.hex_2c.Thm_Formalism_ExponentWindows_TwoDown_two_const_reduce
-- name    : Formalism.ExponentWindows.TwoDown.two_const_reduce
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:34:56.172823+00:00
-- url     : https://prove2.me/theorems/6e2c1ab8-a424-4845-a02f-06adc39cd8d8
-- title:
--   Two Down: two const reduce
-- statement:
--   The Two Down construction uses the two const reduce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LevelsModConstIffOfDownDown.lean#L429-L469
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LevelsModConstIffOfDownDown.lean#L429-L469

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open Formalism.ExponentWindows.TwoDown
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}

theorem Formalism.ExponentWindows.TwoDown.two_const_reduce [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Irreducible ϖ)
    (P₀ P₁ : PowerSeries O) (b₀ b₁ : ℕ) (V₀ V₁ : Submodule O (Fin r → O)) (ρ : ℕ)
    (fρ : PowerSeries O)
    (hρmin : ∀ k : ℕ, C (ϖ ^ k) ∈ Ideal.span {P₁ ^ b₁, P₀ ^ b₀} → ρ ≤ k)
    (hf1 : fρ ∈ Ideal.span {P₁ ^ b₁}) (hf0 : fρ - C (ϖ ^ ρ) ∈ Ideal.span {P₀ ^ b₀})
    (x : Fin r → PowerSeries O) (l₀ l₁ : Fin r → O) (c₀ z₀ c₁ z₁ : Fin r → PowerSeries O)
    (hc₀ : c₀ ∈ ext V₀) (hc₁ : c₁ ∈ ext V₁) (h₀ : x - cst l₀ = c₀ + P₀ ^ b₀ • z₀)
    (h₁ : x - cst l₁ = c₁ + P₁ ^ b₁ • z₁) :
    ∃ (lam lam' : Fin r → O) (μ : Fin r → PowerSeries O), x = cst lam + fρ • cst lam' + μ ∧
      (∃ c z, c ∈ ext V₀ ∧ μ = c + P₀ ^ b₀ • z) ∧ (∃ c z, c ∈ ext V₁ ∧ μ = c + P₁ ^ b₁ • z) := by sorry
