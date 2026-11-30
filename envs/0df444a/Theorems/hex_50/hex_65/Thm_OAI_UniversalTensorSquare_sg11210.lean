-- Prove2me | Theorems.hex_50.hex_65.Thm_OAI_UniversalTensorSquare_sg11210
-- name    : OAI.UniversalTensorSquare.sg11210
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-11T20:35:54.099207+00:00
-- url     : https://prove2.me/theorems/5065965b-0aa6-452e-823b-0b061cf069f7
-- title:
--   OAI.UniversalTensorSquare.sg11210: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sg11210` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes26.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes26.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sg11210 : RowSquare [5,5,1,1,1,1,1,1,1,1,1,1,1,1,1] [7,4,3,3,3,1,1,1]
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.degreeTree62_438All`, `OAI.UniversalTensorSquare.sg36783` and `OAI.UniversalTensorSquare.sg36785` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes26.lean (declaration OAI.UniversalTensorSquare.sg11210)

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg11210 : RowSquare [5,5,1,1,1,1,1,1,1,1,1,1,1,1,1] [7,4,3,3,3,1,1,1] := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
