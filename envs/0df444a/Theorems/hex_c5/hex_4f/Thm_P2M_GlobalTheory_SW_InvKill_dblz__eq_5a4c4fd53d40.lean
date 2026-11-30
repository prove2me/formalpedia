-- Prove2me | Theorems.hex_c5.hex_4f.Thm_P2M_GlobalTheory_SW_InvKill_dblz__eq_5a4c4fd53d40
-- name    : P2M_GlobalTheory_SW_InvKill_dblz__eq_5a4c4fd53d40
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:13:34.970146+00:00
-- url     : https://prove2.me/theorems/c54f0431-c7f3-540f-80d8-d9b38b2b5a83
-- title:
--   P2 M Global Theory SW Inv Kill dblz  eq 5a4c4fd53d40: P2 M Global Theory SW Inv Kill dblz  eq 5a4c4fd53d40
-- statement:
--   The P2 M Global Theory SW Inv Kill dblz  eq 5a4c4fd53d40 construction uses the P2 M Global Theory SW Inv Kill dblz  eq 5a4c4fd53d40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/InvariantPolyDerivKillsDoubledHeatSolution.lean#L313-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/InvariantPolyDerivKillsDoubledHeatSolution.lean#L313-L321

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InvariantPolynomialEqAevalPairingsStatement
import Definitions.hex_38.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivPairingEqZeroOfIsHeatStatement
import Definitions.hex_a6.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InvariantPolyDerivKillsDoubledHeatSolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.InvKill
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} (X : Data E r)
  (idx : Fin g ≃ X.Ψ × Fin r) (x₁ x₂ : Frame X.Ψ r)

theorem P2M_GlobalTheory_SW_InvKill_dblz__eq_5a4c4fd53d40 (z w : Fin n → Fin g → ℂ) : dblz' X idx x₁ x₂ z w = fun τ => Matrix.of fun k a =>
    (lift idx (ellN X x₁ x₂ false) z + lift idx (ellN X x₁ x₂ true) w) (τ, true, k, a) := by sorry

alias «GlobalTheory».«SW».«InvKill».«dblz'_eq» := P2M_GlobalTheory_SW_InvKill_dblz__eq_5a4c4fd53d40
