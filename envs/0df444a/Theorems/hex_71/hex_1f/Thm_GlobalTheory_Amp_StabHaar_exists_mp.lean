-- Prove2me | Theorems.hex_71.hex_1f.Thm_GlobalTheory_Amp_StabHaar_exists_mp
-- name    : GlobalTheory.Amp.StabHaar.exists_mp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:03:48.382765+00:00
-- url     : https://prove2.me/theorems/711ff697-afc3-591c-80d4-801207d69f69
-- title:
--   Stab Haar: exists mp
-- statement:
--   The Stab Haar construction uses the exists mp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerHaarUnimodularNormal.lean#L15-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerHaarUnimodularNormal.lean#L15-L42

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroup
import Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar

theorem GlobalTheory.Amp.StabHaar.exists_mp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] [AddCommGroup F] [Module ℝ F] (ι : E →ₗ[ℝ] F)
    (hι : Function.Injective ι) (N : Module.End ℝ F) (hN : IsNilpotent N) (h : ∀ x, N (ι x) ∈ Set.range ι) (x₀ : E) :
    ∃ T : E → E, MeasurePreserving T μ μ ∧ ∀ x, ι (T x) = ι x₀ + (ι x + N (ι x)) := by sorry
