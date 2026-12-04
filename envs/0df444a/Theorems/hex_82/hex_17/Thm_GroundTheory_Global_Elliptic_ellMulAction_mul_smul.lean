-- Prove2me | Theorems.hex_82.hex_17.Thm_GroundTheory_Global_Elliptic_ellMulAction_mul_smul
-- name    : GroundTheory.Global.Elliptic.ellMulAction_mul_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:37:55.805236+00:00
-- url     : https://prove2.me/theorems/8217e9b3-f863-54ea-8c7d-e4da40e4c1f7
-- title:
--   Elliptic: ell Mul Action mul smul
-- statement:
--   The Elliptic construction uses the ell Mul Action mul smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AlgebraicityClass.lean#L149-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AlgebraicityClass.lean#L149-L152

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

theorem GroundTheory.Global.Elliptic.ellMulAction_mul_smul (a b : ClassGroup (𝓞 K)) (x : ELL K) :
    (ellMulAction σ₀ hK).smul (a * b) x =
      (ellMulAction σ₀ hK).smul a ((ellMulAction σ₀ hK).smul b x) := by sorry
