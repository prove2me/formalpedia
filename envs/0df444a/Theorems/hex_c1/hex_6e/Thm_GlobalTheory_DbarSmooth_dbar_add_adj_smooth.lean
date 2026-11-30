-- Prove2me | Theorems.hex_c1.hex_6e.Thm_GlobalTheory_DbarSmooth_dbar_add_adj_smooth
-- name    : GlobalTheory.DbarSmooth.dbar_add_adj_smooth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:19:32.945678+00:00
-- url     : https://prove2.me/theorems/c16e60bf-51fa-58be-a35c-6d8be0c13c33
-- title:
--   Dbar Smooth: dbar add adj smooth
-- statement:
--   The Dbar Smooth construction uses the dbar add adj smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarPlusAdjointSmooth.lean#L59-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarPlusAdjointSmooth.lean#L59-L77

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
import Definitions.hex_84.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarPlusAdjointSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DbarSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.DbarSmooth.dbar_add_adj_smooth : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ)
    (s : Pt E g → Ext (n + n + g)), IsPeriodMap B τ → ContDiffOn ℝ ∞ h (cov B g) →
    (∀ P ∈ cov B g, 0 < h P) → ContDiffOn ℝ ∞ s (cov B g) →
    ContDiffOn ℝ ∞ (fun Q => dbarV s Q + dbarAdj τ h s Q) (cov B g) := by sorry
