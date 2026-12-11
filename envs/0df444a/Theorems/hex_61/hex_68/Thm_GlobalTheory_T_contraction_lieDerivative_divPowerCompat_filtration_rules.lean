-- Prove2me | Theorems.hex_61.hex_68.Thm_GlobalTheory_T_contraction_lieDerivative_divPowerCompat_filtration_rules
-- name    : GlobalTheory.T.contraction_lieDerivative_divPowerCompat_filtration_rules
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T08:19:56.68953+00:00
-- url     : https://prove2.me/theorems/6168502a-e81a-5775-ae1d-514605be6bde
-- title:
--   T: contraction lie Derivative div Power Compat filtration rules
-- statement:
--   The T construction uses the contraction lie Derivative div Power Compat filtration rules property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContractionLieDerivativeDivPowerCompatFiltrationStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContractionLieDerivativeDivPowerCompatFiltrationStatement.lean#L7-L8

import Mathlib
import Definitions.hex_94.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContractionLieDerivativeDivPowerCompatFiltration
import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_5c.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContractionLieDerivativeDivPowerCompatFiltrationStatement
import Theorems.hex_d8.hex_a7.Thm_GlobalTheory_SS_ArcInf_TwoVar_rel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.contraction_lieDerivative_divPowerCompat_filtration_rules : (∀ (R B : Type) [CommRing R] [CommRing B] [Algebra R B] (J : Ideal B) (δ : DividedPowers J) (v : Derivation R B B), (∀ n, ∀ a ∈ J, v (δ.dpow (n + 1) a) = δ.dpow n a * v a) → ∀ x ∈ rel R δ, ctr v x ∈ rel R δ ∧ lie v x ∈ rel R δ) ∧ ∀ (R B : Type) [CommRing R] [CommRing B] [Algebra R B] (J : Ideal B) (δ : DividedPowers J) (v : Derivation R B B), (∀ n, ∀ a ∈ J, v (δ.dpow (n + 1) a) = δ.dpow n a * v a) → ∀ n, (∀ x ∈ filDR R δ n, ctr v x ∈ filDR R δ n) ∧ (∀ x ∈ filDR R δ (n + 1), dDR R B x ∈ filDR R δ n) ∧ ∀ x ∈ filDR R δ (n + 1), lie v x ∈ filDR R δ n := by sorry
