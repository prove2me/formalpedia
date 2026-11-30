-- Prove2me | Theorems.hex_5d.hex_77.Thm_OAI_NuclearUltrapower_SOS_row_length_71_ca
-- name    : OAI.NuclearUltrapower.SOS.row_length_71_ca
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T07:57:15.348865+00:00
-- url     : https://prove2.me/theorems/5d779a67-2dc5-4892-9f9c-6eb337d4ed1f
-- title:
--   OAI.NuclearUltrapower.SOS.row_length_71_ca: intermediate lemma from OpenAI, A counterexample to the coarse Novikov conjecture (result family 307)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.CoarseAssembly.bounded_geometry_graph_counterexample_unconditional`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A counterexample to the coarse Novikov conjecture (result family 307)*, OpenAI Math Release, September 23, 2026, result family 307, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0), ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NuclearUltrapower.SOS`):
--
--   ```lean
--   theorem row_length_71_ca : rowBuckets71.length = 128
--   ```
--
--   **Definitions.** The statement is written with `OAI.NuclearUltrapower.SOS.Mat3` and `OAI.NuclearUltrapower.SOS.Poly` (definitions bundle `OAIQ229C003` of this split); `OAI.NuclearUltrapower.SOS.rowBuckets71` (definitions bundle `OAIQ229C022` of this split).
--
--   **Used by.** The proof of `OAI.NuclearUltrapower.SOS.row_lengths_ca` of this split imports it.
-- source:
--   OpenAI, A counterexample to the coarse Novikov conjecture (result family 307), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 307; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/ComparatorChallenges/CoarseAssembly.lean; Apache License 2.0)

import Mathlib
import Definitions.hex_92.hex_65.Def_OAIQ229C022

section

attribute [-instance] _root_.OAI.NuclearUltrapower.strongDualInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace NuclearUltrapower.SOS
theorem row_length_71_ca : rowBuckets71.length = 128 := by
  sorry
end NuclearUltrapower.SOS
end

end OAI
end
