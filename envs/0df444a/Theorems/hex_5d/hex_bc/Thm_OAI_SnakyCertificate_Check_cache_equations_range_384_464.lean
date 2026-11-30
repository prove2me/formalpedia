-- Prove2me | Theorems.hex_5d.hex_bc.Thm_OAI_SnakyCertificate_Check_cache_equations_range_384_464
-- name    : OAI.SnakyCertificate.Check.cache_equations_range_384_464
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-29T23:43:08.677723+00:00
-- url     : https://prove2.me/theorems/5dbcc1b7-9a62-4870-b8fd-ff669e2e6701
-- title:
--   OAI.SnakyCertificate.Check.cache_equations_range_384_464: intermediate lemma from OpenAI, Snaky in 21 Maker moves
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.SnakyCertificate.certificate_correct`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Snaky in 21 Maker moves*, OpenAI Math Release, September 25, 2026, result family 187, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SnakyCertificate.Check.cache_equations_range_384_464` of [lean/OAI/Combinatorics/SnakyCertificate/Reconstruction.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/SnakyCertificate/Reconstruction.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SnakyCertificate.Check`):
--
--   ```lean
--   theorem cache_equations_range_384_464 : ∀ i, 384 ≤ i → i < 464 → CacheEquation i
--   ```
--
--   **Definitions.** The statement is written with `OAI.SnakyCertificate.Check.CacheEquation` (definitions bundle `OAIQ114S000` of this split).
--
--   **Used by.** The proof of `OAI.SnakyCertificate.Check.cache_equations_range_304_464` of this split imports it.
-- source:
--   OpenAI, Snaky in 21 Maker moves, OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 187; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Snaky-in-21-Maker-moves-September-25-2026/article.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/SnakyCertificate/Reconstruction.lean (declaration OAI.SnakyCertificate.Check.cache_equations_range_384_464)

import Mathlib
import Definitions.hex_77.hex_86.Def_OAIQ114S000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SnakyCertificate.Check

theorem cache_equations_range_384_464 : ∀ i, 384 ≤ i → i < 464 → CacheEquation i := by
  sorry

end SnakyCertificate.Check

end OAI
end
