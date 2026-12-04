-- Prove2me | Theorems.hex_80.hex_eb.Thm_GlobalTheory_Published_PseudoCoefficientUpq_of_isDS
-- name    : GlobalTheory.Published.PseudoCoefficientUpq.of_isDS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:11:32.349286+00:00
-- url     : https://prove2.me/theorems/80ebe619-754e-589e-90c9-e507d3f5c022
-- title:
--   Pseudo Coefficient Upq: of is DS
-- statement:
--   The Pseudo Coefficient Upq construction uses the of is DS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/PseudoCoefficientUpqTrivial.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/PseudoCoefficientUpqTrivial.lean#L19-L24

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Definitions.hex_44.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableEmbeddingEquiv
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Orb GlobalTheory.AdelicU Formalism.MainNotions.S
noncomputable section
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.PseudoCoefficientUpq.of_isDS (hP : PseudoCoefficientUpq) {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ}
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {σ : Matrix (Fin n) (Fin n) ℂ → (X →L[ℂ] X)}
    (h : IsDS ε lam σ) (μ : Measure (Formalism.REAL.UJ ε)) [μ.IsHaarMeasure] :
    haveI := h.1
    ∃ f : Formalism.REAL.UJ ε → ℂ, IsBiFinite (Formalism.REAL.KG ε) f ∧ IsPseudoCoeff (ujMat ε) μ (ujRep h.2.2.1) f := by sorry
