-- Prove2me | Theorems.hex_c7.hex_54.Thm_GlobalTheory_EisCont_Smooth_matSmooth_of_mem
-- name    : GlobalTheory.EisCont.Smooth.matSmooth_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:47:24.250936+00:00
-- url     : https://prove2.me/theorems/c7545450-cbd3-55b5-8dd3-c87c9d93602a
-- title:
--   Smooth: mat Smooth of mem
-- statement:
--   The Smooth construction uses the mat Smooth of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InducedSectionSmooth.lean#L205-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InducedSectionSmooth.lean#L205-L242

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_8d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixSDblDecZero
import Definitions.hex_22.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyOnto
import Definitions.hex_78.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedKFiniteFiniteDimensional
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_e0.hex_3b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_Garding
import Definitions.hex_2e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionSmooth
import Theorems.hex_5c.hex_c0.Thm_CompanionTheory_D_gk_admitted_Gard_contDiff_Phi
import Theorems.hex_e5.hex_54.Thm_CompanionTheory_D_gk_admitted_Gard_contDiff_integral_comp
import Theorems.hex_6b.hex_41.Thm_CompanionTheory_D_gk_admitted_Gard_integral_mul_right_of_conj
import Theorems.hex_4d.hex_c3.Thm_CompanionTheory_D_gk_admitted_Gard_isCompact_mul_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Set Filter GlobalTheory.Doubling GlobalTheory.EisCont
open CompanionTheory.D.gk.admitted.Gard (contDiff_integral_comp contDiff_Phi isCompact_mul_inv integral_mul_right_of_conj)
open scoped ContDiff NNReal
open GlobalTheory GlobalTheory.EisCont GlobalTheory.EisCont.Smooth
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] {N : ℕ}
  (j : H →* G) (ι : H →* Matrix (Fin N) (Fin N) ℂ)
variable {j ι} {φ : G → ℂ}
variable [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
variable {f : Matrix (Fin N) (Fin N) ℂ → ℝ} (hι : IsEmbedding ι) (h1 : ∀ y, ‖(ι y).det‖ = 1)
include hι h1
variable [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]
variable (hj : Continuous j) {ψ : G → ℂ}
include hj
include μ

theorem GlobalTheory.EisCont.Smooth.matSmooth_of_mem [LocallyCompactSpace G] {P K : Subgroup G} {δ : P →* ℝ≥0} {χ : P →* Circle} {t : ℂ}
    (hI : ∀ g : G, ∃ p : P, ∃ k ∈ K, g = p * k)
    (hK : ∀ k ∈ K, ∃ κ, ι κ ∈ Matrix.unitaryGroup (Fin N) ℂ ∧ ∀ y, k * j y = j (κ * y * κ⁻¹) * k)
    (hφ : φ ∈ indSpace δ K χ t) : MatSmooth j ι φ := by sorry
