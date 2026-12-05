-- Prove2me | Theorems.hex_76.hex_f9.Thm_GlobalTheory_T_aestronglyMeasurable_besselFunction_continuousFamily
-- name    : GlobalTheory.T.aestronglyMeasurable_besselFunction_continuousFamily
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:24:23.780452+00:00
-- url     : https://prove2.me/theorems/76f90f5b-be90-5ddc-85fd-67a67be56b88
-- title:
--   T: aestrongly Measurable bessel Function continuous Family
-- statement:
--   The T construction uses the aestrongly Measurable bessel Function continuous Family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/AestronglyMeasurableBesselFunctionContinuousFamiStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/AestronglyMeasurableBesselFunctionContinuousFamiStatement.lean#L6-L7

import Mathlib
import Definitions.hex_04.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AestronglyMeasurableBesselFunctionContinuousFami
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_e0.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AestronglyMeasurableBesselFunctionContinuousFamiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.aestronglyMeasurable_besselFunction_continuousFamily : ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq) (α : Type) [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α] (μ : Measure α) [SFinite μ] (U : Set α) (γ : α → B.Mat k r) (V : Set (B.Mat k r)) (H : B.Mat k r → (Wq →L[ℂ] Wp)), IsOpen U → ContinuousOn γ U → (∀ x ∈ U, ∀ q, Bs.inSS q → B.sgs q (γ x) ∈ V) → ContinuousOn H V → AEStronglyMeasurable (fun x => B.JF Bs H (γ x)) (μ.restrict U) := by sorry
