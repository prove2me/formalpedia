-- Prove2me | Theorems.hex_b2.hex_d3.Thm_GroundTheory_Global_Elliptic_galClass_mul
-- name    : GroundTheory.Global.Elliptic.galClass_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:22.320944+00:00
-- url     : https://prove2.me/theorems/b2d3f644-3c5d-58fb-9a64-545e42b31a32
-- title:
--   Elliptic: gal Class mul
-- statement:
--   The Elliptic construction uses the gal Class mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AlgebraicityClass.lean#L172-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AlgebraicityClass.lean#L172-L177

import Mathlib
import Definitions.hex_28.hex_ee.Def_GroundTheory_GlobalFields_ComplexMultiplication_Algebraicity
import Definitions.hex_38.hex_f3.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K] (σ₀ : K →+* ℂ)
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK

theorem GroundTheory.Global.Elliptic.galClass_mul (σ τ : ℂ ≃+* ℂ) (hσ : ∀ k : K, σ (σ₀ k) = σ₀ k)
    (hτ : ∀ k : K, τ (σ₀ k) = σ₀ k) :
    galClass σ₀ hK (σ * τ) = galClass σ₀ hK σ * galClass σ₀ hK τ := by sorry
