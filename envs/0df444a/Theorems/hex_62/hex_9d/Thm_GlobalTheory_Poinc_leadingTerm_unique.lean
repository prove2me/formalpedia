-- Prove2me | Theorems.hex_62.hex_9d.Thm_GlobalTheory_Poinc_leadingTerm_unique
-- name    : GlobalTheory.Poinc.leadingTerm_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:03:15.742639+00:00
-- url     : https://prove2.me/theorems/629d04c9-a6b3-5f52-bc23-5411cd23a841
-- title:
--   Poinc: leading Term unique
-- statement:
--   The Poinc construction uses the leading Term unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeadingTermUniqueSupportedBalancedCone.lean#L10-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeadingTermUniqueSupportedBalancedCone.lean#L10-L63

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_0d.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothConeFaceOfInteriorCommonPointStatement
import Definitions.hex_8d.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryEqReflOfCongrModGeThreeStatement
import Definitions.hex_80.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeadingTermUniqueSupportedBalancedCone
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc

theorem GlobalTheory.Poinc.leadingTerm_unique : ∀ (O : Type) [CommRing O] (bar : O → O) (φ : InvFun O) (d : ℕ) (X : Type) [AddCommGroup X]
    [Module O X] [Module.Finite O X] [Module.Projective O X] [Module.Free ℤ X] [Module.Finite ℤ X], IsPolFanOn bar φ X →
    ∀ (r m : ℕ) (γ : Fin r → LinearMap.BilinForm ℤ X) (a : Fin m → X), IsCone bar φ γ → Supports bar φ d γ a →
    ∀ (β : LinearMap.BilinForm ℤ X) (k : ℕ) (c : Fin r → ℕ), 0 < k → (∀ j, 0 < c j) → k • β = ∑ j, c j • γ j →
    (∀ x, x ≠ 0 → 0 < β x x) → ∀ (e : X ≃ₗ[O] X) (N : ℕ), 3 ≤ N → (∀ x, CongMod N (e x) x) →
    d * φ.evalZ β = (∑ i, β (e (a i)) (e (a i)) : ℤ) → ∀ x, e x = x := by sorry
