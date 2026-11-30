-- Prove2me | Theorems.hex_b7.hex_29.Thm_GlobalTheory_RiemConst_Jac_gram_angles
-- name    : GlobalTheory.RiemConst.Jac.gram_angles
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:58:33.316717+00:00
-- url     : https://prove2.me/theorems/b7298e08-01c8-536e-b9ce-5f0788136dc9
-- title:
--   Jac: gram angles
-- statement:
--   The Jac construction uses the gram angles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianMeasureLieAlgebraEqSmulMapChartLebesgu.lean#L117-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianMeasureLieAlgebraEqSmulMapChartLebesgu.lean#L117-L129

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_04.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhaseFrame
import Definitions.hex_50.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentHaarRealSUOfMap
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_NormDetStrongContragredientDomRestrictAnnihilato
import Definitions.hex_9b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryLieAlgebraEntriesOrthonormalFrameStatement
import Definitions.hex_68.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewFamilyInnerReEqStrictLowerAddDiagImStatement
import Definitions.hex_4b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewFamilyEqOfStrictLowerOfDiagImStatement
import Definitions.hex_b1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianMeasureLieAlgebraEqSmulMapChartLebesgu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology GlobalTheory.SUVol GlobalTheory.RiemConst ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.RiemConst GlobalTheory.RiemConst.Jac
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.RiemConst.Jac.gram_angles {r : ℕ} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] (hr : 1 ≤ r) (τ τ' : Ψ) (k k' : Fin (r - 1))
    (f g : Ψ → Fin (r - 1) → ℝ) (hf : ∀ σ j, f σ j = if (σ, j) = (τ, k) then 1 else 0)
    (hg : ∀ σ j, g σ j = if (σ, j) = (τ', k') then 1 else 0) :
    ∑ σ, ∑ a : Fin r, angles (f σ) a * angles (g σ) a = (1 : Matrix Ψ Ψ ℝ) τ τ' *
      (1 + Matrix.replicateCol Unit (fun _ : Fin (r - 1) => (1 : ℝ)) *
        Matrix.replicateRow Unit (fun _ : Fin (r - 1) => (1 : ℝ)) : Matrix (Fin (r - 1)) (Fin (r - 1)) ℝ) k k' := by sorry
