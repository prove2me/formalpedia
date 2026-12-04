-- Prove2me | Theorems.hex_4f.hex_b0.Thm_GroundTheory_Global_Elliptic_galClass_eq_one_iff
-- name    : GroundTheory.Global.Elliptic.galClass_eq_one_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:13.557487+00:00
-- url     : https://prove2.me/theorems/4fb0c004-0226-53ca-a396-f8e5127af50e
-- title:
--   Elliptic: gal Class eq one iff
-- statement:
--   The Elliptic construction uses the gal Class eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AlgebraicityClass.lean#L179-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AlgebraicityClass.lean#L179-L186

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

theorem GroundTheory.Global.Elliptic.galClass_eq_one_iff (σ : ℂ ≃+* ℂ) (hσ : ∀ k : K, σ (σ₀ k) = σ₀ k) (x : ELL K) :
    galClass σ₀ hK σ = 1 ↔ σ (ELL.j x) = ELL.j x := by sorry
