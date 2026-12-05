-- Prove2me | Theorems.hex_7f.hex_8b.Thm_GlobalTheory_T_norm_sh_sum_sub_sum_sh_le
-- name    : GlobalTheory.T.norm_sh_sum_sub_sum_sh_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:38:15.401161+00:00
-- url     : https://prove2.me/theorems/7f8bbc41-b28e-5ba5-8692-351098aafadd
-- title:
--   T: norm sh sum sub sum sh le
-- statement:
--   The T construction uses the norm sh sum sub sum sh le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UntiltSumSubLeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UntiltSumSubLeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltSumSubLe
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_a2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltSumSubLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_sh_sum_sub_sum_sh_le : ∀ (l : ℕ) [Fact l.Prime] (ι : Type) (s : Finset ι) (r : ℝ) (x : ι → Fl l), 0 ≤ r → (∀ i ∈ s, ‖sh (x i)‖ ≤ r) → ‖sh (∑ i ∈ s, x i) - ∑ i ∈ s, sh (x i)‖ ≤ ‖(l : ℂ_[l])‖ * r ∧ ‖sh (∑ i ∈ s, x i)‖ ≤ r := by sorry
