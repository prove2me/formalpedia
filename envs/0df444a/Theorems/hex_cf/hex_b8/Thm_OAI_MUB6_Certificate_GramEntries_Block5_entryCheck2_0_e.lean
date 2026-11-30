-- Prove2me | Theorems.hex_cf.hex_b8.Thm_OAI_MUB6_Certificate_GramEntries_Block5_entryCheck2_0_e
-- name    : OAI.MUB6.Certificate.GramEntries.Block5.entryCheck2_0_e
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-10T13:08:55.511205+00:00
-- url     : https://prove2.me/theorems/cfb84199-577f-420f-b66f-d38e1ac68bdb
-- title:
--   OAI.MUB6.Certificate.GramEntries.Block5.entryCheck2_0_e: intermediate lemma from OpenAI, The maximum number of mutually unbiased bases in dimension six
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.MUB6.fourier_and_family_bound`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The maximum number of mutually unbiased bases in dimension six*, OpenAI Math Release, September 24, 2026, result family 266, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.MUB6.Certificate.GramEntries.Block5.entryCheck2_0` of [lean/OAI/Analysis/MutuallyUnbiased/GramEntries/Block5Row2.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/MutuallyUnbiased/GramEntries/Block5Row2.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.MUB6.Certificate.GramEntries.Block5`, with `open GramRows GramNormalization GramPolynomial`, `open scoped BigOperators`):
--
--   ```lean
--   theorem entryCheck2_0_e : entry2_0 =
--       Integer.Sparse.collectLevels keyLess GramFunctions.Block5.form2.size
--         (List.ofFn fun k => Integer.Sparse.scale ((GramFunctions.Block5.form2.terms k).coefficient) (rows2_0 k))
--   ```
--
--   **Definitions.** The statement is written with `OAI.MUB6.Certificate.Integer.Sparse` and `OAI.MUB6.Certificate.Integer.Sparse.scale` (definitions bundle `OAIQ106E000` of this split); `OAI.MUB6.GramNormalization.Key` and `OAI.MUB6.Certificate.GramPolynomial.keyLess` (definitions bundle `OAIQ106E002` of this split); `OAI.MUB6.Certificate.GramFunctions.TaggedTerm` and `OAI.MUB6.Certificate.Integer.Sparse.collectLevels` (definitions bundle `OAIQ106E010` of this split); `OAI.MUB6.Certificate.GramFunctions.Block5.form2` (definitions bundle `OAIQ106E018` of this split); `OAI.MUB6.Certificate.GramEntries.Block5.entry2_0` (definitions bundle `OAIQ106E035` of this split); `OAI.MUB6.Certificate.GramEntries.Block5.rows2_0` (definitions bundle `OAIQ106E041` of this split); `OAI.MUB6.Certificate.GramFunctions.LinearForm` (definitions bundle `OAIQ106E196` of this split).
--
--   **Used by.** The proof of `OAI.MUB6.Certificate.GramEntries.Block5.entryEval2_0_e` of this split imports it.
-- source:
--   OpenAI, The maximum number of mutually unbiased bases in dimension six, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 266; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/MutuallyUnbiased/GramEntries/Block5Row2.lean (declaration OAI.MUB6.Certificate.GramEntries.Block5.entryCheck2_0)

import Mathlib
import Lean.Elab.Tactic.Omega
import Definitions.hex_3c.hex_32.Def_OAIQ106E035
import Definitions.hex_6e.hex_b4.Def_OAIQ106E041

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramEntries.Block5

open GramRows GramNormalization GramPolynomial
open scoped BigOperators

theorem entryCheck2_0_e : entry2_0 =
    Integer.Sparse.collectLevels keyLess GramFunctions.Block5.form2.size
      (List.ofFn fun k => Integer.Sparse.scale ((GramFunctions.Block5.form2.terms k).coefficient) (rows2_0 k)) := by
  sorry

end MUB6.Certificate.GramEntries.Block5

end OAI
end
