-- Prove2me | Theorems.hex_87.hex_3f.Thm_OAI_UniversalTensorSquare_sg21239
-- name    : OAI.UniversalTensorSquare.sg21239
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-11T21:59:29.009777+00:00
-- url     : https://prove2.me/theorems/873f3aa1-1e2c-4233-a922-08213ddf754b
-- title:
--   OAI.UniversalTensorSquare.sg21239: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sg21239` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes51.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes51.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sg21239 : RowSquare [8,7,3,2,2,2,2,2,2,2,1,1] [7,4,2,2,2,2,2,2,2,2,2,2,1,1,1]
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.degreeTree43_441All`, `OAI.UniversalTensorSquare.sg28458`, `OAI.UniversalTensorSquare.sg28505`, `OAI.UniversalTensorSquare.sg28539`, `OAI.UniversalTensorSquare.sg29175` and `OAI.UniversalTensorSquare.sg29219` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes51.lean (declaration OAI.UniversalTensorSquare.sg21239)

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

lemma sg21239 : RowSquare [8,7,3,2,2,2,2,2,2,2,1,1] [7,4,2,2,2,2,2,2,2,2,2,2,1,1,1] := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
