-- Prove2me | Theorems.hex_4d.hex_23.Thm_UnitaryProducts_Prose_log_band_projector
-- name    : UnitaryProducts.Prose.log_band_projector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:36:13.420016+00:00
-- url     : https://prove2.me/theorems/4d23e846-70e3-5133-8ff6-88e4918590db
-- title:
--   Prose: log band projector
-- statement:
--   Section 4.3: selecting the logarithm eigenvectors by membership of their
--   phases in the walk's band gives exactly its interval spectral projector. The
--   selection equivalence is the last conclusion of `walk_band_log`. This projector
--   is orthogonal and commutes with the logarithm, hence with its half-step phases.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitTransfer.lean#L92-L108
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitTransfer.lean#L92-L108

module
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_5d.hex_ce.Def_UnitaryProducts_PaperProof_UnifiedProducts
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_5a.hex_ac.Def_UnitaryProducts_Walks_WalkScalarCut
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.ContinuousMap.Units
public import Definitions.hex_ac.hex_98.Def_UnitaryProducts_Prose_WalkComparisonJRS
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_1a.hex_06.Def_UnitaryProducts_PaperProof_ThmTransfer
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_fe.hex_cf.Def_UnitaryProducts_Prose_UnitTransfer
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.log_band_projector {A : 𝕄} (hA : A.IsHermitian) (α β : ℝ)
    (hselect : ∀ i, hA.eigenvalues i ∈ Icc α β ↔
      ∃ θ ∈ Ioo α β, Complex.exp (-I * (θ : ℂ)) =
        Complex.exp (-I * (hA.eigenvalues i : ℂ))) :
    let B := {x : ℝ | ∃ θ ∈ Ioo α β,
      Complex.exp (-I * (θ : ℂ)) = Complex.exp (-I * (x : ℂ))}
    specProj hA B = specProj hA (Icc α β) ∧
      IsStarProjection (specProj hA B) ∧ Commute (specProj hA B) A ∧
      ∀ t : ℝ, Commute (specProj hA B) (evol A t) := by sorry
