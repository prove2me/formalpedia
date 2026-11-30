-- Prove2me | Theorems.hex_c2.hex_de.Thm_GlobalTheory_ThA_QuotCut_weil
-- name    : GlobalTheory.ThA.QuotCut.weil
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:57:25.707738+00:00
-- url     : https://prove2.me/theorems/c2de8085-9cdb-508c-813c-407bd53848e6
-- title:
--   Quot Cut: weil
-- statement:
--   The Quot Cut construction uses the weil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsOrbQuotWithDensity.lean#L161-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsOrbQuotWithDensity.lean#L161-L231

import Mathlib
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_7a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ThresholdProductsBounded
import Definitions.hex_16.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsOrbQuotWithDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.MainNotions.S GlobalTheory.ThA Formalism.QuantumDeterminants MeasureTheory Matrix
open Formalism.FourierDecayAlt.P.Dx2.OrbJ
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.QuotCut

theorem GlobalTheory.ThA.QuotCut.weil {k r : ℕ} (x : B.Mat k r) (hx : IsUnit x.det) (μR : Measure (Mt k r))
    (hR : B.IsHaarOn (C6.Rset x) μR) (μ : Measure (B.SS k r)) [SFinite μ]
    (hinvμ : ∀ a ∈ C6.Rset x, MeasurePreserving (C6.actR x a) μ μ)
    (Θ : B.SS k r → ENNReal) (hΘ : Measurable Θ)
    (h1 : ∀ᵐ p ∂μ, ∫⁻ a, Θ (C6.actR x (Matrix.of a) p) ∂μR = 1)
    (f : B.SS k r → ENNReal) (hf : Measurable f) :
    ∫⁻ p, f p ∂μ = ∫⁻ p, (∫⁻ a, f (C6.actR x (Matrix.of a) p) ∂μR) ∂(μ.withDensity Θ) := by sorry
