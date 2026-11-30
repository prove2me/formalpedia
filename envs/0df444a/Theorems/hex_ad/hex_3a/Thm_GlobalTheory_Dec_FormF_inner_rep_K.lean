-- Prove2me | Theorems.hex_ad.hex_3a.Thm_GlobalTheory_Dec_FormF_inner_rep_K
-- name    : GlobalTheory.Dec.FormF.inner_rep_K
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:36:05.214404+00:00
-- url     : https://prove2.me/theorems/ad3a6b78-4c4b-4760-8831-2c8eeaf69763
-- title:
--   Form F: inner rep K
-- statement:
--   The Form F construction uses the inner rep K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InnerRepK.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InnerRepK.lean#L20-L24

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

theorem GlobalTheory.Dec.FormF.inner_rep_K {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (h : IsURepOn (Kset ε) σ) {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : g ∈ Kset ε) (x y : H) : ⟪σ g x, y⟫_ℂ = ⟪x, σ (star g) y⟫_ℂ := by sorry
