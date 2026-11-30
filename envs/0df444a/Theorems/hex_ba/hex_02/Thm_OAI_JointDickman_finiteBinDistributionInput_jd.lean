-- Prove2me | Theorems.hex_ba.hex_02.Thm_OAI_JointDickman_finiteBinDistributionInput_jd
-- name    : OAI.JointDickman.finiteBinDistributionInput_jd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-31T20:25:53.59919+00:00
-- url     : https://prove2.me/theorems/ba02f41b-1f0f-42e1-889a-ed9e6b254cbe
-- title:
--   OAI.JointDickman.finiteBinDistributionInput_jd: intermediate lemma from OpenAI, The joint Dickman law for consecutive integers
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.JointDickmanPaper.joint_law`, `OAI.JointDickmanPaper.increasing_order` and `OAI.JointDickmanPaper.decreasing_order`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The joint Dickman law for consecutive integers*, OpenAI Math Release, September 24, 2026, result family 12, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.JointDickman.finiteBinDistributionInput` of [lean/OAI/NumberTheory/JointDickman/Arithmetic/FiniteBinDistributionDischarge.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/NumberTheory/JointDickman/Arithmetic/FiniteBinDistributionDischarge.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.JointDickman`, with `open Finset`):
--
--   ```lean
--    theorem finiteBinDistributionInput_jd : PublishedInputs.FiniteBinDistributionInput
--   ```
--
--   **Definitions.** The statement is written with `OAI.JointDickman.PublishedInputs.FiniteBinDistributionInput` (definitions bundle `OAIQ083J001` of this split).
--
--   **Used by.** The proof of `OAI.JointDickman.jointDickmanLaw_unconditional_jd` of this split imports it.
-- source:
--   OpenAI, The joint Dickman law for consecutive integers, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 12; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/NumberTheory/JointDickman/Arithmetic/FiniteBinDistributionDischarge.lean (declaration OAI.JointDickman.finiteBinDistributionInput)

import Mathlib
import Definitions.hex_89.hex_8e.Def_OAIQ083J001

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace JointDickman
open Finset

 theorem finiteBinDistributionInput_jd : PublishedInputs.FiniteBinDistributionInput := by
  sorry

end JointDickman

end OAI
end
