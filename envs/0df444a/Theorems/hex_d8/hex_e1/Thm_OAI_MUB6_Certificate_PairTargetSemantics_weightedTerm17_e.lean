-- Prove2me | Theorems.hex_d8.hex_e1.Thm_OAI_MUB6_Certificate_PairTargetSemantics_weightedTerm17_e
-- name    : OAI.MUB6.Certificate.PairTargetSemantics.weightedTerm17_e
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-06T05:41:06.8712+00:00
-- url     : https://prove2.me/theorems/d8e1b24f-2b80-4974-b9ed-2489e36966f8
-- title:
--   OAI.MUB6.Certificate.PairTargetSemantics.weightedTerm17_e: intermediate lemma from OpenAI, The maximum number of mutually unbiased bases in dimension six
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.MUB6.fourier_and_family_bound`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The maximum number of mutually unbiased bases in dimension six*, OpenAI Math Release, September 24, 2026, result family 266, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.MUB6.Certificate.PairTargetSemantics.weightedTerm17` of [lean/OAI/Analysis/MutuallyUnbiased/PairTargets/Weighted17.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/MutuallyUnbiased/PairTargets/Weighted17.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.MUB6.Certificate.PairTargetSemantics`):
--
--   ```lean
--   theorem weightedTerm17_e {H : CMatrix} (hH : IsHadamard H) :
--       (47029248 : ℝ) * weightedAverage H term17 =
--         Integer.Sparse.eval integerTerm17 (PairSemantics.momentVector H)
--   ```
--
--   **Definitions.** The statement is written with `OAI.MUB6.Certificate.Integer.Sparse.eval` (definitions bundle `OAIQ106E000` of this split); `OAI.MUB6.Certificate.PairSemantics.momentVector` (definitions bundle `OAIQ106E071` of this split); `OAI.MUB6.Certificate.PairTargetSemantics.integerTerm17`, `OAI.MUB6.Certificate.PairTargetSemantics.term17` and `OAI.MUB6.Certificate.PairTargetSemantics.weightedAverage` (definitions bundle `OAIQ106E140` of this split); `OAI.MUB6.CMatrix` and `OAI.MUB6.IsHadamard` (the published bundle `Def_MUBSix`).
--
--   **Used by.** The proofs of `OAI.MUB6.Certificate.PairTargetSemantics.expandedIdentity1_e` and `OAI.MUB6.pair_cross_certificate_e` of this split import it.
-- source:
--   OpenAI, The maximum number of mutually unbiased bases in dimension six, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 266; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/MutuallyUnbiased/PairTargets/Weighted17.lean (declaration OAI.MUB6.Certificate.PairTargetSemantics.weightedTerm17)

import Mathlib
import Definitions.hex_17.hex_08.Def_MUBSix
import Definitions.hex_be.hex_fc.Def_OAIQ106E071
import Definitions.hex_98.hex_6d.Def_OAIQ106E140

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairTargetSemantics

theorem weightedTerm17_e {H : CMatrix} (hH : IsHadamard H) :
    (47029248 : ℝ) * weightedAverage H term17 =
      Integer.Sparse.eval integerTerm17 (PairSemantics.momentVector H) := by
  sorry

end MUB6.Certificate.PairTargetSemantics

end OAI
end
