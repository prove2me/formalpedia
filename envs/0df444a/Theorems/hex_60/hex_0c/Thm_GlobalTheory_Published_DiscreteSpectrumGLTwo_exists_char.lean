-- Prove2me | Theorems.hex_60.hex_0c.Thm_GlobalTheory_Published_DiscreteSpectrumGLTwo_exists_char
-- name    : GlobalTheory.Published.DiscreteSpectrumGLTwo.exists_char
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T06:44:53.067034+00:00
-- url     : https://prove2.me/theorems/600c3b62-517d-58a7-9433-ba8df2c83e11
-- title:
--   Discrete Spectrum GLTwo: exists char
-- statement:
--   The Discrete Spectrum GLTwo construction uses the exists char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/DiscreteSpectrumGLTwoOfCuspidalSpectrum.lean#L277-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/DiscreteSpectrumGLTwoOfCuspidalSpectrum.lean#L277-L282

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_aa.hex_fb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsDiscreteOfIsNormalised_4239c47e35479b35
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Definitions.hex_c5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterPrescribedCentre
import Definitions.hex_12.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteSpectrumGLTwoOfCuspidalSpectrum_fe97da3f31f7b8b0
import Theorems.hex_c9.hex_66.Thm_GlobalTheory_CuspRep_RankOne_exists_char

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.AutomorphicL2Unitary
open GlobalTheory GlobalTheory.Published
open GlobalTheory.DiscChar
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.Published.DiscreteSpectrumGLTwo.exists_char (H : DiscreteSpectrumGLTwo) {ω : HChar E} (hω : ω.IsUnitary)
    {V : Submodule ℂ (Sm E 2)} (hV : IsDiscreteWith ω V) {φ : Sm E 2} (hφ : φ ∈ V) (hc : ¬ IsCuspidal φ.1) :
    ∃ χ : HChar E, χ ^ 2 = ω ∧ χ.IsUnitary ∧ ∀ ψ ∈ V, ∃ c : ℂ, ∀ g, ψ.1 g = c * (χ.1 (GeneralLinearGroup.det g) : ℂˣ) := by sorry
