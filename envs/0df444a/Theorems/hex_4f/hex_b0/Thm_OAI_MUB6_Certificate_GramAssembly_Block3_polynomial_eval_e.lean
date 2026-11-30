-- Prove2me | Theorems.hex_4f.hex_b0.Thm_OAI_MUB6_Certificate_GramAssembly_Block3_polynomial_eval_e
-- name    : OAI.MUB6.Certificate.GramAssembly.Block3.polynomial_eval_e
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-06T08:41:02.914822+00:00
-- url     : https://prove2.me/theorems/4fb04b01-5bd3-46b7-a346-8e08e7829f00
-- title:
--   OAI.MUB6.Certificate.GramAssembly.Block3.polynomial_eval_e: intermediate lemma from OpenAI, The maximum number of mutually unbiased bases in dimension six
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.MUB6.fourier_and_family_bound`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The maximum number of mutually unbiased bases in dimension six*, OpenAI Math Release, September 24, 2026, result family 266, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.MUB6.Certificate.GramAssembly.Block3.polynomial_eval` of [lean/OAI/Analysis/MutuallyUnbiased/GramAssembly/Block3.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/MutuallyUnbiased/GramAssembly/Block3.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.MUB6.Certificate.GramAssembly.Block3`, with `open scoped BigOperators`):
--
--   ```lean
--   theorem polynomial_eval_e (x : Fin 2886 → ℝ) :
--       Integer.Sparse.eval polynomial x =
--         ∑ i : Fin 27, ∑ j : Fin 27, (weights i j : ℝ) * Integer.Sparse.eval (entries i j) x
--   ```
--
--   **Definitions.** The statement is written with `OAI.MUB6.Certificate.Integer.Sparse.eval` (definitions bundle `OAIQ106E000` of this split); `OAI.MUB6.Certificate.GramAssembly.Block3.weights` (definitions bundle `OAIQ106E002` of this split); `OAI.MUB6.Certificate.GramAssembly.Block3.entries` (definitions bundle `OAIQ106E005` of this split); `OAI.MUB6.Certificate.GramAssembly.Block3.polynomial` (definitions bundle `OAIQ106E007` of this split).
--
--   **Used by.** The proof of `OAI.MUB6.Certificate.GramAssembly.Block3.polynomial_interpretation_e` of this split imports it.
-- source:
--   OpenAI, The maximum number of mutually unbiased bases in dimension six, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 266; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/MutuallyUnbiased/GramAssembly/Block3.lean (declaration OAI.MUB6.Certificate.GramAssembly.Block3.polynomial_eval)

import Mathlib
import Lean.Elab.Tactic.Omega
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_00.hex_02.Def_OAIQ106E005
import Definitions.hex_27.hex_00.Def_OAIQ106E007

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block3

open scoped BigOperators

theorem polynomial_eval_e (x : Fin 2886 → ℝ) :
    Integer.Sparse.eval polynomial x =
      ∑ i : Fin 27, ∑ j : Fin 27, (weights i j : ℝ) * Integer.Sparse.eval (entries i j) x := by
  sorry

end MUB6.Certificate.GramAssembly.Block3

end OAI
end
