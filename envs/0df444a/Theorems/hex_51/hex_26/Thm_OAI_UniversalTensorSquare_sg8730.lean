-- Prove2me | Theorems.hex_51.hex_26.Thm_OAI_UniversalTensorSquare_sg8730
-- name    : OAI.UniversalTensorSquare.sg8730
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T22:49:34.820775+00:00
-- url     : https://prove2.me/theorems/51262609-3b31-4ae6-b82c-ae7921963f1b
-- title:
--   OAI.UniversalTensorSquare.sg8730: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sg8730` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes20.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes20.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sg8730 : RowSquare [6,6,2,1,1,1,1,1,1,1] [4,3,3,2,2,2,1,1,1,1,1]
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.degreeTree43_163All`, `OAI.UniversalTensorSquare.degreeTree43_194All`, `OAI.UniversalTensorSquare.degreeTree43_199All`, `OAI.UniversalTensorSquare.degreeTree43_242All`, `OAI.UniversalTensorSquare.degreeTree43_249All`, `OAI.UniversalTensorSquare.degreeTree43_31All`, `OAI.UniversalTensorSquare.degreeTree43_395All`, `OAI.UniversalTensorSquare.degreeTree43_413All`, `OAI.UniversalTensorSquare.degreeTree43_44All`, `OAI.UniversalTensorSquare.degreeTree43_450All`, `OAI.UniversalTensorSquare.degreeTree43_476All`, `OAI.UniversalTensorSquare.degreeTree43_488All`, `OAI.UniversalTensorSquare.degreeTree43_521All`, `OAI.UniversalTensorSquare.degreeTree43_530All`, `OAI.UniversalTensorSquare.degreeTree43_561All`, `OAI.UniversalTensorSquare.sg23880`, `OAI.UniversalTensorSquare.sg24275`, `OAI.UniversalTensorSquare.sg25532`, `OAI.UniversalTensorSquare.sg25687` and `OAI.UniversalTensorSquare.sg26697` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes20.lean (declaration OAI.UniversalTensorSquare.sg8730)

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

lemma sg8730 : RowSquare [6,6,2,1,1,1,1,1,1,1] [4,3,3,2,2,2,1,1,1,1,1] := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
