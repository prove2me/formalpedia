-- Prove2me | Theorems.hex_d5.hex_1a.Thm_OAI_CycleClique_patterns_15_7_19_verified
-- name    : OAI.CycleClique.patterns_15_7_19_verified
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-30T19:32:26.037432+00:00
-- url     : https://prove2.me/theorems/d51ab6d1-968c-45d0-aff7-f3dde5db3393
-- title:
--   OAI.CycleClique.patterns_15_7_19_verified: intermediate lemma from OpenAI, Cycle-clique Ramsey numbers
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.CycleClique.thm_main`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Cycle-clique Ramsey numbers*, OpenAI Math Release, September 25, 2026, result family 189, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.CycleClique.patterns_15_7_19_verified` of [lean/OAI/Combinatorics/Ramsey/CycleClique/Patterns15x7.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Combinatorics/Ramsey/CycleClique/Patterns15x7.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.CycleClique`, with `open scoped SimpleGraph`):
--
--   ```lean
--   theorem patterns_15_7_19_verified : ∀ D ∈ patterns_15_7_19, PatternVerified 15 7 D
--   ```
--
--   **Definitions.** The statement is written with `OAI.CycleClique.PatternVerified` (definitions bundle `OAIQ107D000` of this split); `OAI.CycleClique.patterns_15_7_19` (definitions bundle `OAIQ107D007` of this split).
--
--   **Used by.** The proof of `OAI.CycleClique.finite_patterns_15_7` of this split imports it.
-- source:
--   OpenAI, Cycle-clique Ramsey numbers, OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 189; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Cycle-clique-Ramsey-numbers-September-25-2026/Cycle-clique-Ramsey-numbers-September-25-2026.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Combinatorics/Ramsey/CycleClique/Patterns15x7.lean (declaration OAI.CycleClique.patterns_15_7_19_verified)

import Mathlib
import Definitions.hex_ae.hex_c2.Def_OAIQ107D000
import Definitions.hex_7a.hex_9b.Def_OAIQ107D007

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace CycleClique
open scoped SimpleGraph

theorem patterns_15_7_19_verified : ∀ D ∈ patterns_15_7_19, PatternVerified 15 7 D := by
  sorry

end CycleClique

end OAI
end
