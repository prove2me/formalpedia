-- Prove2me | Theorems.hex_be.hex_ab.Thm_GlobalTheory_BesselEquiv_integral_smul_comp_of_measurePreserving
-- name    : GlobalTheory.BesselEquiv.integral_smul_comp_of_measurePreserving
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:46:43.674142+00:00
-- url     : https://prove2.me/theorems/beab2813-1bcf-42b2-801a-0b7fac6c2f54
-- title:
--   Bessel Equiv: integral smul comp of measure Preserving
-- statement:
--   The Bessel Equiv construction uses the integral smul comp of measure Preserving property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselGapGrowthBound.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselGapGrowthBound.lean#L15-L28

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_16.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselCharacterUnipotentRadicalPropertiesStatement
import Definitions.hex_3a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSubgroupParameterMeasurePreservingStatement
import Definitions.hex_79.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapVanishingStatement
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_2d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapGrowthBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.BesselEquiv

theorem GlobalTheory.BesselEquiv.integral_smul_comp_of_measurePreserving {X Wp : Type} [MeasurableSpace X] [NormedAddCommGroup Wp]
    [NormedSpace ℂ Wp] [CompleteSpace Wp] {μ : Measure X} {T : X → X} (hT : MeasurePreserving T μ μ)
    {F F' : X → (Wp →L[ℂ] Wp)} (hF : Integrable F μ) (c : ℂ) (A : Wp →L[ℂ] Wp)
    (h : ∀ᵐ p ∂μ, F' p = c • A.comp (F (T p))) :
    ∫ p, F' p ∂μ = c • A.comp (∫ p, F p ∂μ) := by sorry
