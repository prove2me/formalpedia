-- Prove2me | Theorems.hex_bf.hex_56.Thm_GlobalTheory_TorusLip_torus_lipschitz_l2_bound
-- name    : GlobalTheory.TorusLip.torus_lipschitz_l2_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:04:32.663549+00:00
-- url     : https://prove2.me/theorems/bf56091b-a1ec-5258-b60d-ef4c12018208
-- title:
--   Torus Lip: torus lipschitz l2 bound
-- statement:
--   The Torus Lip construction uses the torus lipschitz l2 bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneParameterConjugationBound.lean#L34-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneParameterConjugationBound.lean#L34-L145

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
import Definitions.hex_19.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRepMatrixCoefficientBoundStatement
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarSubgroupBiInvariantStatement
import Definitions.hex_b7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalVolumeGrowthStatement
import Definitions.hex_4b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneParameterConjugationBound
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
open GlobalTheory GlobalTheory.TorusLip

theorem GlobalTheory.TorusLip.torus_lipschitz_l2_bound {G ι : Type} [Fintype ι] [TopologicalSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [SFinite μ] (β : G → ℝ) (hβ : Measurable β) (hβ0 : ∀ g, 0 ≤ β g)
    (Φ : ι → ℝ → G → ℂ) (hΦ : ∀ i, Continuous fun p : ℝ × G => Φ i p.1 p.2) (D : G → ℂ) (M s : ℝ) (hM : 0 ≤ M)
    (hs : |s| ≤ 1) (B : ι → ℝ)
    (hD : ∀ g, ∃ y : ι → ℝ, ∑ i, y i ^ 2 ≤ M ∧ D g = ∫ t in (0:ℝ)..s, ∑ i, (y i : ℂ) * Φ i t g)
    (hB : ∀ i t, |t| ≤ 1 → Integrable (fun g => β g * ‖Φ i t g‖ ^ 2) μ ∧ ∫ g, β g * ‖Φ i t g‖ ^ 2 ∂μ ≤ B i) :
    ∫ g, β g * ‖D g‖ ^ 2 ∂μ ≤ M * s ^ 2 * ∑ i, B i := by sorry
