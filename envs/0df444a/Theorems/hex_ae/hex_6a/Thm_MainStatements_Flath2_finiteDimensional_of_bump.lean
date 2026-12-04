-- Prove2me | Theorems.hex_ae.hex_6a.Thm_MainStatements_Flath2_finiteDimensional_of_bump
-- name    : MainStatements.Flath2.finiteDimensional_of_bump
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:26:59.390514+00:00
-- url     : https://prove2.me/theorems/ae6ad6cf-be9d-511e-b62b-7f749917f6fd
-- title:
--   Flath2: finite Dimensional of bump
-- statement:
--   The Flath2 construction uses the finite Dimensional of bump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/FlatHermitianReps/AdmissibleRepresentationFactorisation.lean#L92-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/FlatHermitianReps/AdmissibleRepresentationFactorisation.lean#L92-L146

import Definitions.hex_99.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePartActDiscreteSeriesHomFactorwise
import Definitions.hex_53.hex_7f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_IrredSt
import Definitions.hex_a0.hex_0b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_AdmissibleRepresentationFactorisation
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.PRep (IsAdmissible)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped InnerProductSpace
open MainStatements MainStatements.Flath2
open GlobalTheory.PRep (fixed smoothPart smoothRep IsSmooth)
open scoped Topology
set_option maxHeartbeats 400000

theorem MainStatements.Flath2.finiteDimensional_of_bump {G E : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {π : G →* (E →L[ℂ] E)} (hπ : IsUnitaryRep π) (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {φ : G → ℂ} (hφc : Continuous φ) (hφ1 : φ 1 = 1) {A : Set G} (hA : IsOpen A) (h1 : (1 : G) ∈ A)
    (hbump : ∀ N ∈ 𝓝 (1 : G), ∃ b : G → ℝ, Continuous b ∧ HasCompactSupport b ∧ 0 ≤ b ∧ b 1 = 1 ∧
      Function.support b ⊆ N ∧ IsCompactOperator (repOp π μ fun g => (b g : ℂ)))
    (X : Submodule ℂ E) (hX : ∀ x ∈ X, ∀ g ∈ A, ⟪x, π g x⟫_ℂ = ⟪x, x⟫_ℂ * φ g) : FiniteDimensional ℂ X := by sorry
