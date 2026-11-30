-- Prove2me | Theorems.hex_58.hex_31.Thm_GlobalTheory_Dec_FormF_inner_rep
-- name    : GlobalTheory.Dec.FormF.inner_rep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:28:03.417542+00:00
-- url     : https://prove2.me/theorems/5831f83e-879b-53f8-8f9a-df126f9aa82f
-- title:
--   Form F: inner rep
-- statement:
--   The Form F construction uses the inner rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InnerRepK.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InnerRepK.lean#L15-L18

import Mathlib
import Definitions.hex_5f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ScalarOfMultOne
import Definitions.hex_2b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerRepK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.FormF
variable {n : ℕ}

theorem GlobalTheory.Dec.FormF.inner_rep {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (h : IsURepOn G σ) {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ G)
    (x y : H) : ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ := by sorry
