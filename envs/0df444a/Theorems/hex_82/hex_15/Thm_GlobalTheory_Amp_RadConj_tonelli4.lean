-- Prove2me | Theorems.hex_82.hex_15.Thm_GlobalTheory_Amp_RadConj_tonelli4
-- name    : GlobalTheory.Amp.RadConj.tonelli4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:21:14.665964+00:00
-- url     : https://prove2.me/theorems/821519d9-5aeb-53a4-aecc-dfdb04d2b89f
-- title:
--   Rad Conj: tonelli4
-- statement:
--   The Rad Conj construction uses the tonelli4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralFlagUnipotentEqStabilizerTimesSection.lean#L292-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralFlagUnipotentEqStabilizerTimesSection.lean#L292-L305

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_5a.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_4e.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralRadicalEqTopSectionSplitStatement
import Definitions.hex_49.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralFlagUnipotentEqStabilizerTimesSection
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RadConj

theorem GlobalTheory.Amp.RadConj.tonelli4 {Y X Q P : Type} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Q] [MeasurableSpace P]
    (μY : Measure Y) (μX : Measure X) (μQ : Measure Q) (μP : Measure P) [SFinite μY] [SFinite μX] [SFinite μQ] [SFinite μP]
    (G : Y → X → Q → P → ℝ≥0∞) (hG : Measurable fun t : (Y × X) × Q × P => G t.1.1 t.1.2 t.2.1 t.2.2) :
    ∫⁻ y, ∫⁻ x, ∫⁻ q, ∫⁻ p, G y x q p ∂μP ∂μQ ∂μX ∂μY = ∫⁻ t, ∫⁻ x, ∫⁻ p, G t.2 x t.1 p ∂μP ∂μX ∂(μQ.prod μY) := by sorry
