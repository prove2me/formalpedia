-- Prove2me | Theorems.hex_c1.hex_51.Thm_OAI_SnakyCertificate_Check_cache_summary_595
-- name    : OAI.SnakyCertificate.Check.cache_summary_595
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-29T23:45:43.508024+00:00
-- url     : https://prove2.me/theorems/c151c773-d655-4fb5-b5ff-5c7a8823a013
-- title:
--   OAI.SnakyCertificate.Check.cache_summary_595: intermediate lemma from OpenAI, Snaky in 21 Maker moves
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.SnakyCertificate.certificate_correct`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Snaky in 21 Maker moves*, OpenAI Math Release, September 25, 2026, result family 187, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SnakyCertificate.Check.cache_summary_595` of [lean/OAI/Combinatorics/SnakyCertificate/Summaries.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/SnakyCertificate/Summaries.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SnakyCertificate.Check`):
--
--   ```lean
--   theorem cache_summary_595 :
--       (denote cache_595).A = {(-1, 0)} ∧
--       (denote cache_595).H.card = 222 ∧
--       (denote cache_595).height = 27
--   ```
--
--   **Definitions.** The statement is written with `OAI.SnakyCertificate.Check.cache_595` and `OAI.SnakyCertificate.Check.denote` (definitions bundle `OAIQ114S000` of this split); `OAI.SnakyCertificate.Cell` and `OAI.SnakyCertificate.RowData` (the published bundle `Def_SnakyCertificate`).
--
--   **Used by.** The proof of `OAI.SnakyCertificate.certificate_correct` of this split imports it.
-- source:
--   OpenAI, Snaky in 21 Maker moves, OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 187; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Snaky-in-21-Maker-moves-September-25-2026/article.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/SnakyCertificate/Summaries.lean (declaration OAI.SnakyCertificate.Check.cache_summary_595)

import Mathlib
import Definitions.hex_92.hex_be.Def_SnakyCertificate
import Definitions.hex_77.hex_86.Def_OAIQ114S000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SnakyCertificate.Check

theorem cache_summary_595 :
    (denote cache_595).A = {(-1, 0)} ∧
    (denote cache_595).H.card = 222 ∧
    (denote cache_595).height = 27 := by
  sorry

end SnakyCertificate.Check

end OAI
end
