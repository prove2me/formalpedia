-- Prove2me | Theorems.hex_64.hex_90.Thm_GlobalTheory_Amp_StabHaar_map_eq_of_lift
-- name    : GlobalTheory.Amp.StabHaar.map_eq_of_lift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:13:08.273437+00:00
-- url     : https://prove2.me/theorems/6490be02-0483-51b2-ad7c-7965b7cfbfee
-- title:
--   Stab Haar: map eq of lift
-- statement:
--   The Stab Haar construction uses the map eq of lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerHaarUnimodularNormal.lean#L440-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerHaarUnimodularNormal.lean#L440-L443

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
variable {r : ℕ}
variable {k : ℕ}
variable {j : ℕ}

theorem GlobalTheory.Amp.StabHaar.map_eq_of_lift {Q Y : Type*} [MeasurableSpace Q] [MeasurableSpace Y] {μ : Measure Q} {φ : Q → Y} (hφ : Measurable φ)
    {f : Y → Y} (hf : Measurable f) {T : Q → Q} (hT : MeasurePreserving T μ μ) (h : ∀ q, f (φ q) = φ (T q)) :
    (μ.map φ).map f = μ.map φ := by sorry
