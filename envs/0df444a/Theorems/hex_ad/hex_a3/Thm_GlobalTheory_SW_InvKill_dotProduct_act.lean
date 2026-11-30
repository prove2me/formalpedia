-- Prove2me | Theorems.hex_ad.hex_a3.Thm_GlobalTheory_SW_InvKill_dotProduct_act
-- name    : GlobalTheory.SW.InvKill.dotProduct_act
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:46:52.702728+00:00
-- url     : https://prove2.me/theorems/ada3477b-3199-506e-bb13-228385e9fe64
-- title:
--   Inv Kill: dot Product act
-- statement:
--   The Inv Kill construction uses the dot Product act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/InvariantPolyDerivKillsDoubledHeatSolution.lean#L149-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/InvariantPolyDerivKillsDoubledHeatSolution.lean#L149-L158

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
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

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
open MvPolynomial
variable {T J : Type} [Fintype T] [Fintype J] {n r g p q : ℕ}

theorem GlobalTheory.SW.InvKill.dotProduct_act (c : T → Bool → Matrix (Fin n) (Fin n) ℂ) (x y : Ell T n r → ℂ) :
    x ⬝ᵥ act c y = act (fun t b => (c t b)ᵀ) x ⬝ᵥ y := by sorry
