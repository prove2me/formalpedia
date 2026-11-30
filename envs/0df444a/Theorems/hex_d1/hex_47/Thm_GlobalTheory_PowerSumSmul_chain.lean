-- Prove2me | Theorems.hex_d1.hex_47.Thm_GlobalTheory_PowerSumSmul_chain
-- name    : GlobalTheory.PowerSumSmul.chain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:08:00.937198+00:00
-- url     : https://prove2.me/theorems/d1471cf1-3d67-5626-83ee-01b59962999b
-- title:
--   Power Sum Smul: chain
-- statement:
--   The Power Sum Smul construction uses the chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsumSmul.lean#L95-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsumSmul.lean#L95-L141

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

theorem GlobalTheory.PowerSumSmul.chain (j : ℕ) (hj1 : 1 ≤ j) (hjN : j < N) (q f S : ℝ) (hq : 2 < q) (hf : (Fintype.card ι : ℝ) ≤ f)
    (w r : ι → Fin N → ℝ) (hdom : ∀ τ (a b : Fin N), a ≤ b → w τ b ≤ w τ a) (hS : ∀ τ i, |w τ i| ≤ S)
    (hgap : ∀ τ, 4 * f * S ≤ (q - 2) * (w τ ⟨j - 1, by omega⟩ - w τ ⟨j, hjN⟩)) (hD : DegData j q r) :
    0 ≤ ∑ τ, ∑ i, -(w τ i) * r τ i := by sorry
