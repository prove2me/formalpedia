-- Prove2me | Theorems.hex_8c.hex_d5.Thm_OAI_UniversalTensorSquare_sg16159
-- name    : OAI.UniversalTensorSquare.sg16159
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-11T21:24:06.791438+00:00
-- url     : https://prove2.me/theorems/8cd5dedf-7625-4a2d-ad86-9d4f45d93b17
-- title:
--   OAI.UniversalTensorSquare.sg16159: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sg16159` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes39.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes39.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sg16159 : RowSquare [5,5,4,3,3,2,1,1,1,1,1,1,1,1,1] [6,6,6,6,6,1]
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.degreeTree62_178All`, `OAI.UniversalTensorSquare.sg32076`, `OAI.UniversalTensorSquare.sg32228`, `OAI.UniversalTensorSquare.sg32405`, `OAI.UniversalTensorSquare.sg32828`, `OAI.UniversalTensorSquare.sg32829`, `OAI.UniversalTensorSquare.sg33066`, `OAI.UniversalTensorSquare.sg33410`, `OAI.UniversalTensorSquare.sg34610`, `OAI.UniversalTensorSquare.sg35373`, `OAI.UniversalTensorSquare.sg35377`, `OAI.UniversalTensorSquare.sg35462`, `OAI.UniversalTensorSquare.sg35466`, `OAI.UniversalTensorSquare.sg37704`, `OAI.UniversalTensorSquare.sg37705` and `OAI.UniversalTensorSquare.sg38916` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes39.lean (declaration OAI.UniversalTensorSquare.sg16159)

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

lemma sg16159 : RowSquare [5,5,4,3,3,2,1,1,1,1,1,1,1,1,1] [6,6,6,6,6,1] := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
