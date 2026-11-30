-- Prove2me | Theorems.hex_79.hex_4a.Thm_OAI_MUB6_Certificate_GramAssembly_Block3_row_eval_22
-- name    : OAI.MUB6.Certificate.GramAssembly.Block3.row_eval_22
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-01T16:47:59.130353+00:00
-- url     : https://prove2.me/theorems/794a258b-e11d-4213-b8c1-65b371696e2f
-- title:
--   OAI.MUB6.Certificate.GramAssembly.Block3.row_eval_22: intermediate lemma from OpenAI, The maximum number of mutually unbiased bases in dimension six
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.MUB6.fourier_and_family_bound`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The maximum number of mutually unbiased bases in dimension six*, OpenAI Math Release, September 24, 2026, result family 266, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.MUB6.Certificate.GramAssembly.Block3.row_eval_22` of [lean/OAI/Analysis/MutuallyUnbiased/GramAssembly/Block3.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/MutuallyUnbiased/GramAssembly/Block3.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.MUB6.Certificate.GramAssembly.Block3`, with `open scoped BigOperators`):
--
--   ```lean
--   theorem row_eval_22 (x : Fin 2886 → ℝ) :
--       Integer.Sparse.eval node597 x =
--         ∑ j : Fin 27, (weights 22 j : ℝ) * Integer.Sparse.eval (entries 22 j) x
--   ```
--
--   **Definitions.** The statement is written with `OAI.MUB6.Certificate.Integer.Sparse.eval` (definitions bundle `OAIQ106D000` of this split); `OAI.MUB6.Certificate.GramAssembly.Block3.weights` (definitions bundle `OAIQ106D001` of this split); `OAI.MUB6.Certificate.GramAssembly.Block3.node597` (definitions bundle `OAIQ106D075` of this split); `OAI.MUB6.Certificate.GramAssembly.Block3.entries` (definitions bundle `OAIQ106D142` of this split).
--
--   **Used by.** The proof of `OAI.MUB6.Certificate.GramAssembly.Block3.rows_eval` of this split imports it.
-- source:
--   OpenAI, The maximum number of mutually unbiased bases in dimension six, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 266; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/MutuallyUnbiased/GramAssembly/Block3.lean (declaration OAI.MUB6.Certificate.GramAssembly.Block3.row_eval_22)

import Mathlib
import Lean.Elab.Tactic.Omega
import Definitions.hex_3a.hex_10.Def_OAIQ106D142

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block3

open scoped BigOperators

theorem row_eval_22 (x : Fin 2886 → ℝ) :
    Integer.Sparse.eval node597 x =
      ∑ j : Fin 27, (weights 22 j : ℝ) * Integer.Sparse.eval (entries 22 j) x := by
  sorry

end MUB6.Certificate.GramAssembly.Block3

end OAI
end
