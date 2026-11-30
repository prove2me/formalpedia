-- Prove2me | Theorems.hex_73.hex_51.Thm_GlobalTheory_Dec_ConstTermNorm_integrable_translate_mul
-- name    : GlobalTheory.Dec.ConstTermNorm.integrable_translate_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:42:33.971138+00:00
-- url     : https://prove2.me/theorems/73518799-a035-5927-b811-cf5d9a459791
-- title:
--   Const Term Norm: integrable translate mul
-- statement:
--   The Const Term Norm construction uses the integrable translate mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryRepMatrixCoefficientBound.lean#L56-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryRepMatrixCoefficientBound.lean#L56-L88

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_a4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarBallGrowthUnitaryJ
import Definitions.hex_d4.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableExpNegMulOfSublevelGrowth
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarSubgroupBiInvariantStatement
import Definitions.hex_b7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalVolumeGrowthStatement
import Definitions.hex_15.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilFormulaWithCutoffSubgroupStatement
import Definitions.hex_ff.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRepMatrixCoefficientBound
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.ConstTermNorm
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

theorem GlobalTheory.Dec.ConstTermNorm.integrable_translate_mul (ν μ : Measure G) [SFinite ν] [SFinite μ] (D : G → ℝ) (hD0 : ∀ g, 0 ≤ D g)
    (hDi : ∀ g, D g⁻¹ = D g) (hDm : ∀ g h, D (g * h) ≤ D g + D h) (c C C' : ℝ) (hc : 0 ≤ c)
    (hν : Integrable (fun m => Real.exp (-(c / 2 * D m))) ν)
    (hμ : Integrable (fun m => Real.exp (-(c / 2 * D m))) μ) (a b : G → ℂ) (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ g, ‖a g‖ ≤ C * Real.exp (-(c * D g))) (hbb : ∀ g, ‖b g‖ ≤ C' * Real.exp (-(c * D g))) :
    Integrable (fun p : G × G => a (p.1 * p.2) * b p.2) (ν.prod μ) := by sorry
