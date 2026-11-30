-- Prove2me | Theorems.hex_8d.hex_99.Thm_GlobalTheory_PowerSumSmul_psum_eq
-- name    : GlobalTheory.PowerSumSmul.psum_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:52:33.054851+00:00
-- url     : https://prove2.me/theorems/8d996e38-bcf1-4c19-9189-9755277ec79b
-- title:
--   Power Sum Smul: psum eq
-- statement:
--   The Power Sum Smul construction uses the psum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsumSmul.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsumSmul.lean#L23-L34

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

theorem GlobalTheory.PowerSumSmul.psum_eq (r : ι → Fin N → ℝ) (τ : ι) {m : ℕ} (hm : m ≤ N) :
    psum r τ m = ∑ k ∈ range m, ext (r τ) k := by sorry
