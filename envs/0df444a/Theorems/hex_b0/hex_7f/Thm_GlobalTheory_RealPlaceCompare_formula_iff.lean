-- Prove2me | Theorems.hex_b0.hex_7f.Thm_GlobalTheory_RealPlaceCompare_formula_iff
-- name    : GlobalTheory.RealPlaceCompare.formula_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:33:02.523133+00:00
-- url     : https://prove2.me/theorems/b07f5f0a-d518-549c-8f54-5bda89b1c114
-- title:
--   Real Place Compare: formula iff
-- statement:
--   The Real Place Compare construction uses the formula iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MeasurePreservingGlue.lean#L486-L506
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MeasurePreservingGlue.lean#L486-L506

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ActionCoordinates
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_aa.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariant
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LintegralComplexEqLintegralSqrtMulExpStatement
import Definitions.hex_62.hex_87.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPointStatement
import Definitions.hex_1b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadricStatement
import Definitions.hex_3c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourierInversionHaarSymmFormStatement
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealPlaceCompare
open MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke
open scoped ENNReal
variable {P Q P' Q' : ℕ}

theorem GlobalTheory.RealPlaceCompare.formula_iff (c : CDHaar) {β : ℝ} (hβ : β ≠ 0) {x₀ : PerpendicularEmbedding.Sp P Q} (h0 : PerpendicularEmbedding.qf x₀ = β)
    {A : Matrix (Fin P ⊕ Fin Q) (Fin P' ⊕ Fin Q') ℂ} {j : UpqT P' Q' → UpqT P Q}
    (h : PerpendicularEmbedding.IsPerpEmb x₀ A j) (hr : Set.range j = {g | PerpendicularEmbedding.act g x₀ = x₀})
    (ν : Measure (PerpendicularEmbedding.Sp P Q)) (hν : ∀ᵐ y ∂ν, PerpendicularEmbedding.qf y = β) (κ : ℝ≥0∞)
    {s t : PerpendicularEmbedding.Sp P Q → UpqT P Q} (hs : ∀ y, PerpendicularEmbedding.qf y = β → PerpendicularEmbedding.act (s y) x₀ = y)
    (ht : ∀ y, PerpendicularEmbedding.qf y = β → PerpendicularEmbedding.act (t y)⁻¹ x₀ = y) :
    (∀ f : UpqT P Q → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂(c.cd P Q) =
      κ * ∫⁻ y, (∫⁻ g', f (s y * j g') ∂(c.cd P' Q')) ∂ν) ↔
    (∀ f : UpqT P Q → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂(c.cd P Q) =
      κ * ∫⁻ y in {y | PerpendicularEmbedding.qf y = β}, (∫⁻ g', f (j g' * t y) ∂(c.cd P' Q')) ∂ν) := by sorry
