-- Prove2me | Theorems.hex_ca.hex_37.Thm_GlobalTheory_T_isHomogeneous_of_mul_isHomogeneous_of_ne_zero_right
-- name    : GlobalTheory.T.isHomogeneous_of_mul_isHomogeneous_of_ne_zero_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:50:33.972027+00:00
-- url     : https://prove2.me/theorems/ca377ccf-9c71-5a5d-b02e-b0e49cc87026
-- title:
--   T: is Homogeneous of mul is Homogeneous of ne zero right
-- statement:
--   The T construction uses the is Homogeneous of mul is Homogeneous of ne zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsHomogeneousOfMulIsHomogeneousOfNeZeroRightStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsHomogeneousOfMulIsHomogeneousOfNeZeroRightStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHomogeneousOfMulIsHomogeneousOfNeZeroRight
import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
import Definitions.hex_e2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHomogeneousOfMulIsHomogeneousOfNeZeroRightStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric GlobalTheory.LieBase GlobalTheory.GrassTop
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isHomogeneous_of_mul_isHomogeneous_of_ne_zero_right : ∀ {σ : Type} (P Q : MvPolynomial σ ℝ) (a b : ℕ), Q ≠ 0 → Q.IsHomogeneous b → (P * Q).IsHomogeneous (a + b) → P.IsHomogeneous a := by sorry
