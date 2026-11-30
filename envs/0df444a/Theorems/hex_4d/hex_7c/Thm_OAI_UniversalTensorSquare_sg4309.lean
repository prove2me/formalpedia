-- Prove2me | Theorems.hex_4d.hex_7c.Thm_OAI_UniversalTensorSquare_sg4309
-- name    : OAI.UniversalTensorSquare.sg4309
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T21:38:15.466881+00:00
-- url     : https://prove2.me/theorems/4d7c8cfa-24ea-43d7-98a8-871fd4020c66
-- title:
--   OAI.UniversalTensorSquare.sg4309: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sg4309` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes9.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes9.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sg4309 : RowSquare [7,4,2,1,1,1] [4,4,3,2,2,1]
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.degreeTree62_216All`, `OAI.UniversalTensorSquare.degreeTree62_220All`, `OAI.UniversalTensorSquare.sg32900`, `OAI.UniversalTensorSquare.sg32904`, `OAI.UniversalTensorSquare.sg32907`, `OAI.UniversalTensorSquare.sg33756`, `OAI.UniversalTensorSquare.sg33758`, `OAI.UniversalTensorSquare.sg33766`, `OAI.UniversalTensorSquare.sg33768`, `OAI.UniversalTensorSquare.sg33772`, `OAI.UniversalTensorSquare.sg34257`, `OAI.UniversalTensorSquare.sg34431` and `OAI.UniversalTensorSquare.sg34433` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes9.lean (declaration OAI.UniversalTensorSquare.sg4309)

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

lemma sg4309 : RowSquare [7,4,2,1,1,1] [4,4,3,2,2,1] := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
