-- Prove2me | Theorems.hex_da.hex_ee.Thm_OAI_Laughlin_Spin_pairInclusion_raising_s50
-- name    : OAI.Laughlin.Spin.pairInclusion_raising_s50
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-31T20:46:53.593234+00:00
-- url     : https://prove2.me/theorems/daee9527-6e9f-47fa-90c3-c4a417b0cbf8
-- title:
--   OAI.Laughlin.Spin.pairInclusion_raising_s50: intermediate lemma from OpenAI, A Fock-space inequality and the Laughlin spectral gap
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Laughlin.planar_gap`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A Fock-space inequality and the Laughlin spectral gap*, OpenAI Math Release, September 24, 2026, result family 269, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Laughlin.Spin.pairInclusion_raising` of [lean/OAI/Analysis/Laughlin/Pair/LadderIntertwining.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/Laughlin/Pair/LadderIntertwining.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Laughlin.Spin`, with `open scoped BigOperators Matrix`):
--
--   ```lean
--   theorem pairInclusion_raising_s50 (Q : ℕ) (hQ : 0 < Q) :
--       totalRaise Q Q * pairInclusion Q = pairInclusion Q * raiseMatrix (2*Q-2)
--   ```
--
--   **Definitions.** The statement is written with `OAI.Laughlin.Spin.pairInclusion` (definitions bundle `OAIQ050L006` of this split); `OAI.Laughlin.Spin.raiseMatrix` and `OAI.Laughlin.Spin.totalRaise` (definitions bundle `OAIQ050L010` of this split).
--
--   **Used by.** The proofs of `OAI.Laughlin.Rotation.physicalPairInclusion_SU2_s50` and `OAI.Laughlin.Spin.threeGram_raising_s50` of this split import it.
-- source:
--   OpenAI, A Fock-space inequality and the Laughlin spectral gap, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 269; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/Laughlin/Pair/LadderIntertwining.lean (declaration OAI.Laughlin.Spin.pairInclusion_raising)

import Mathlib
import Definitions.hex_01.hex_e5.Def_OAIQ050L010

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Spin
open scoped BigOperators Matrix

theorem pairInclusion_raising_s50 (Q : ℕ) (hQ : 0 < Q) :
    totalRaise Q Q * pairInclusion Q = pairInclusion Q * raiseMatrix (2*Q-2) := by
  sorry

end Laughlin.Spin

end OAI
end
