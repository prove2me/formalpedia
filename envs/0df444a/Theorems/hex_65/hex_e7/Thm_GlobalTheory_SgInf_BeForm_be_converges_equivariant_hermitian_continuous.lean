-- Prove2me | Theorems.hex_65.hex_e7.Thm_GlobalTheory_SgInf_BeForm_be_converges_equivariant_hermitian_continuous
-- name    : GlobalTheory.SgInf.BeForm.be_converges_equivariant_hermitian_continuous
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:06:06.869165+00:00
-- url     : https://prove2.me/theorems/65e7b108-d6b9-5cce-b797-a52c8ff56d97
-- title:
--   Be Form: be converges equivariant hermitian continuous
-- statement:
--   The Be Form construction uses the be converges equivariant hermitian continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFormConvergesEquivariantHermitian.lean#L278-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFormConvergesEquivariantHermitian.lean#L278-L301

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_32.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroupStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
import Definitions.hex_36.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselConstantBoundsOfGeTwoNPowFiveStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_c5.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormConvergesEquivariantHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.BeForm
variable {k r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Wp : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]

theorem GlobalTheory.SgInf.BeForm.be_converges_equivariant_hermitian_continuous : ∀ (k r : ℕ) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] [CompleteSpace Wp] (σ : Mat k r → (H →L[ℂ] H)) (w : H) (a : ℝ) (μG : Measure (Mt k r)) (d : ℝ) (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (π : Mat k r → (Wp →L[ℂ] Wp)) (μS : Measure (Mt k r)) , Std σ w a μG d → Side z π μS → ∀ V : Set H, (∀ g ∈ GG k r, ∀ v ∈ V, σ g v ∈ V) → Decay σ V a → ∀ u ∈ V, ∀ u' ∈ V, Integrable (fun s : Mt k r => coef σ u u' (Matrix.of s) • PiS (psiGen k r z c) π (Matrix.of s)⁻¹) μS ∧ (∀ t ∈ Sset k r z, be (psiGen k r z c) π μS σ (σ t u) u' = (PiS (psiGen k r z c) π t).comp (be (psiGen k r z c) π μS σ u u') ∧ be (psiGen k r z c) π μS σ u (σ t u') = (be (psiGen k r z c) π μS σ u u').comp (PiS (psiGen k r z c) π t⁻¹)) ∧ ContinuousLinearMap.adjoint (be (psiGen k r z c) π μS σ u u') = be (psiGen k r z c) π μS σ u' u ∧ ContinuousOn (fun x => be (psiGen k r z c) π μS σ (σ x u) u') (GG k r) := by sorry
