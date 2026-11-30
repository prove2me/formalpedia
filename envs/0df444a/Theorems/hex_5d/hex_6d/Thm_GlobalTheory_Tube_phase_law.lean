-- Prove2me | Theorems.hex_5d.hex_6d.Thm_GlobalTheory_Tube_phase_law
-- name    : GlobalTheory.Tube.phase_law
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:08:56.791035+00:00
-- url     : https://prove2.me/theorems/5d6d72d0-7477-5aa4-9eb3-a2bb11354c89
-- title:
--   Tube: phase law
-- statement:
--   The Tube construction uses the phase law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/KapMulLast.lean#L377-L399
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/KapMulLast.lean#L377-L399

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KapMulLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.Tube
variable {k : ℕ} {η : ℝ}

theorem GlobalTheory.Tube.phase_law (hη : η = 1 ∨ η = -1) {μ : Measure (PI.MtM (k + 1))} (hμ : PI.IsHaarOnM (UH (Hd k η)) μ)
    {t : ℝ} (ht : t ≤ 1) : ∃ τ : Measure ℂ,
      (∀ B, MeasurableSet B → τ B = μ ((fun g => ph (Matrix.of g)) ⁻¹' B ∩ tubeO k η t)) ∧ τ Set.univ < ⊤ ∧
        τ {z | ‖z‖ ≠ 1} = 0 ∧ ∀ u : ℂ, ‖u‖ = 1 → τ.map (fun z => u * z) = τ := by sorry
