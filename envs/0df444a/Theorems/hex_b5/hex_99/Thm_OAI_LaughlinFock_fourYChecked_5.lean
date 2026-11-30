-- Prove2me | Theorems.hex_b5.hex_99.Thm_OAI_LaughlinFock_fourYChecked_5
-- name    : OAI.LaughlinFock.fourYChecked_5
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-28T18:22:40.813264+00:00
-- url     : https://prove2.me/theorems/b5991a40-671c-4ad1-8a86-7f228a99f14a
-- title:
--   OAI.LaughlinFock.fourYChecked_5: intermediate lemma from OpenAI, A Fock-space inequality and the Laughlin spectral gap
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.LaughlinFock.thm_fock`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A Fock-space inequality and the Laughlin spectral gap*, OpenAI Math Release, September 24, 2026, result family 269, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.LaughlinFock.fourYChecked_5` of [lean/OAI/Analysis/LaughlinFock/Certificate05.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/LaughlinFock/Certificate05.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.LaughlinFock`, with `open scoped BigOperators Matrix ComplexOrder`):
--
--   ```lean
--   theorem fourYChecked_5 (r s : CopyLabel 5) :
--       integerRowsFourTrace 5 r s = fourYData_5 r s
--   ```
--
--   **Definitions.** The statement is written with `OAI.LaughlinFock.CopyLabel` (definitions bundle `OAIQ084L000` of this split); `OAI.LaughlinFock.fourYData_5` (definitions bundle `OAIQ084L036` of this split); `OAI.LaughlinFock.integerRowsFourTrace` (definitions bundle `OAIQ084L043` of this split).
--
--   **Used by.** The proof of `OAI.LaughlinFock.certificate_four` of this split imports it.
-- source:
--   OpenAI, A Fock-space inequality and the Laughlin spectral gap, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 269; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/LaughlinFock/Certificate05.lean (declaration OAI.LaughlinFock.fourYChecked_5)

import Mathlib
import Definitions.hex_40.hex_28.Def_OAIQ084L036
import Definitions.hex_85.hex_7f.Def_OAIQ084L043

section

attribute [-instance] _root_.OAI.LaughlinFock.instDecidableEqFockRotationSpace _root_.OAI.LaughlinFock.instFintypeFockRotationSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace LaughlinFock
open scoped BigOperators Matrix ComplexOrder

theorem fourYChecked_5 (r s : CopyLabel 5) :
    integerRowsFourTrace 5 r s = fourYData_5 r s := by
  sorry

end LaughlinFock
end

end OAI
end
