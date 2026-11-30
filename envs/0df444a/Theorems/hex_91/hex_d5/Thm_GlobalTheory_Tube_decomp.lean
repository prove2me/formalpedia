-- Prove2me | Theorems.hex_91.hex_d5.Thm_GlobalTheory_Tube_decomp
-- name    : GlobalTheory.Tube.decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:14:30.92906+00:00
-- url     : https://prove2.me/theorems/91d5f5fa-4079-5476-88cb-bf5b725b8b0d
-- title:
--   Tube: decomp
-- statement:
--   The Tube construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/KapMulLast.lean#L226-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/KapMulLast.lean#L226-L259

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

theorem GlobalTheory.Tube.decomp (hη : η = 1 ∨ η = -1) {g : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hg : g ∈ UH (Hd k η))
    (h : nsq (row g) < 1) : top η g ∈ UH (1 : Matrix (Fin k) (Fin k) ℂ) ∧ ‖ph g‖ = 1 ∧ nsq (bet g) = nsq (row g) ∧
      g = kap (top η g) (ph g) * sec η (bet g) := by sorry
