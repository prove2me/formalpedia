-- Prove2me | Theorems.hex_d5.hex_14.Thm_OAI_MUB6_Certificate_PairSemantics_sound3441_e
-- name    : OAI.MUB6.Certificate.PairSemantics.sound3441_e
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-06T05:23:01.1212+00:00
-- url     : https://prove2.me/theorems/d51425c5-81d8-48e9-b2eb-0a00eb6b95fc
-- title:
--   OAI.MUB6.Certificate.PairSemantics.sound3441_e: intermediate lemma from OpenAI, The maximum number of mutually unbiased bases in dimension six
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.MUB6.fourier_and_family_bound`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The maximum number of mutually unbiased bases in dimension six*, OpenAI Math Release, September 24, 2026, result family 266, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.MUB6.Certificate.PairSemantics.sound3441` of [lean/OAI/Analysis/MutuallyUnbiased/PairSemantics/Sound53.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/MutuallyUnbiased/PairSemantics/Sound53.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.MUB6.Certificate.PairSemantics`, with `open scoped BigOperators`):
--
--   ```lean
--   theorem sound3441_e {H : CMatrix} (hH : IsHadamard H) :
--       injectiveMoment H node3441 = Sparse.eval value3441 (momentVector H)
--   ```
--
--   **Definitions.** The statement is written with `OAI.MUB6.injectiveMoment` (definitions bundle `OAIQ106E000` of this split); `OAI.MUB6.Certificate.Sparse.eval` (definitions bundle `OAIQ106E002` of this split); `OAI.MUB6.Certificate.PairSemantics.momentVector` (definitions bundle `OAIQ106E071` of this split); `OAI.MUB6.Certificate.PairSemantics.node3441` (definitions bundle `OAIQ106E141` of this split); `OAI.MUB6.Certificate.PairSemantics.value3441` (definitions bundle `OAIQ106E148` of this split); `OAI.MUB6.CMatrix` and `OAI.MUB6.IsHadamard` (the published bundle `Def_MUBSix`).
--
--   **Used by.** The proofs of `OAI.MUB6.Certificate.MixedSourceBridge.rowSound2193_e`, `OAI.MUB6.Certificate.MixedSourceBridge.rowSound2198_e`, `OAI.MUB6.Certificate.MixedSourceBridge.rowSound2202_e`, `OAI.MUB6.Certificate.MixedSourceBridge.rowSound2240_e`, `OAI.MUB6.Certificate.MixedSourceBridge.rowSound2261_e`, `OAI.MUB6.Certificate.PairSourceBridge.allRowsSound_e`, `OAI.MUB6.Certificate.PairSourceBridge.rowSound28_e`, `OAI.MUB6.Certificate.PairSourceBridge.rowSound37_e`, `OAI.MUB6.Certificate.PairSourceBridge.rowSound72_e` and `OAI.MUB6.Certificate.PairSourceBridge.rowSound93_e` of this split import it.
-- source:
--   OpenAI, The maximum number of mutually unbiased bases in dimension six, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 266; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/MutuallyUnbiased/PairSemantics/Sound53.lean (declaration OAI.MUB6.Certificate.PairSemantics.sound3441)

import Mathlib
import Definitions.hex_17.hex_08.Def_MUBSix
import Definitions.hex_be.hex_fc.Def_OAIQ106E071
import Definitions.hex_56.hex_21.Def_OAIQ106E141
import Definitions.hex_a1.hex_ba.Def_OAIQ106E148

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

open scoped BigOperators

theorem sound3441_e {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node3441 = Sparse.eval value3441 (momentVector H) := by
  sorry

end MUB6.Certificate.PairSemantics

end OAI
end
