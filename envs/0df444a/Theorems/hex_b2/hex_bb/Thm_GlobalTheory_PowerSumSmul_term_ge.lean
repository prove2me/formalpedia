-- Prove2me | Theorems.hex_b2.hex_bb.Thm_GlobalTheory_PowerSumSmul_term_ge
-- name    : GlobalTheory.PowerSumSmul.term_ge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:52:30.772735+00:00
-- url     : https://prove2.me/theorems/b2bbecee-4d99-40cb-9756-e70f04ef0757
-- title:
--   Power Sum Smul: term ge
-- statement:
--   The Power Sum Smul construction uses the term ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsumSmul.lean#L66-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsumSmul.lean#L66-L93

import Mathlib
import Definitions.hex_89.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsumSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.PowerSumSmul
variable {ι : Type} [Fintype ι] {N : ℕ}

theorem GlobalTheory.PowerSumSmul.term_ge (j : ℕ) (hj1 : 1 ≤ j) (hjN : j < N) (w r : Fin N → ℝ) (P : ℝ)
    (hdom : ∀ a b : Fin N, a ≤ b → w b ≤ w a)
    (hs : ∀ m, 1 ≤ m → m < N → ∑ k ∈ range m, ext r k ≤ P) (h0 : ∑ k ∈ range N, ext r k = 0) :
    P * (ext w (N - 1) - ext w 0) + (ext w (j - 1) - ext w j) * (P - ∑ k ∈ range j, ext r k) ≤
      ∑ i, -(w i) * r i := by sorry
