-- Prove2me | Theorems.hex_d1.hex_4e.Thm_GlobalTheory_ConjStabiliserHaar_conj_lintegral_eq
-- name    : GlobalTheory.ConjStabiliserHaar.conj_lintegral_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:22:01.026559+00:00
-- url     : https://prove2.me/theorems/d14e236f-ceb0-5baa-8874-947fc7c778b7
-- title:
--   Conj Stabiliser Haar: conj lintegral eq
-- statement:
--   The Conj Stabiliser Haar construction uses the conj lintegral eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SimilitudeConjPreservesUnitaryHaarAtFinitePlace.lean#L124-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SimilitudeConjPreservesUnitaryHaarAtFinitePlace.lean#L124-L166

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_a3.hex_51.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnitaryGroupStabilizersUnimodularFinitePlac
import Definitions.hex_f9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalUnitaryGroupTuplesTopologicalFacts
import Definitions.hex_7f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardFrameGramDetNeZero
import Definitions.hex_de.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFlagDualBasis
import Definitions.hex_67.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHaarFrameStabiliserCompatibleFibreStatement
import Definitions.hex_45.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramMapFibreMeasureUnitriangularInvariantStatement
import Definitions.hex_84.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SimilitudeConjPreservesUnitaryHaarAtFinitePlace
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.ConjStabiliserHaar
variable {G X : Type} [Group G] [MulAction G X]
variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X]

theorem GlobalTheory.ConjStabiliserHaar.conj_lintegral_eq (x0 : X) (hcl : IsClosed (MulAction.stabilizer G x0 : Set G))
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant] (ρ : Measure X)
    (μ1 : Measure (MulAction.stabilizer G x0)) (hμ1 : μ1.IsHaarMeasure)
    (hw : ∀ f : G → ℝ≥0∞, Measurable f → ∀ sec : X → G,
      (∀ y, (∃ g : G, g • x0 = y) → sec y • x0 = y) →
      ∫⁻ g, f g ∂μG = ∫⁻ y, ∫⁻ h', f (sec y * (h' : G)) ∂μ1 ∂ρ)
    (R : X ≃ᵐ X) (hR : ∀ (g : G) (x : X), R (g • x) = g • R x) (hρ : ρ.map R = ρ)
    (s : G) (hs : s • x0 = R x0)
    (μ0 : Measure (MulAction.stabilizer G x0)) (hμ0 : μ0.IsHaarMeasure)
    (f : G → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ h : MulAction.stabilizer G x0, f (s * (h : G) * s⁻¹) ∂μ0 =
      ∫⁻ h : MulAction.stabilizer G x0, f (h : G) ∂μ0 := by sorry
