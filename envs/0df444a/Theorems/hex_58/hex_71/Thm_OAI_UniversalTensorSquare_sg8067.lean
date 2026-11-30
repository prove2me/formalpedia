-- Prove2me | Theorems.hex_58.hex_71.Thm_OAI_UniversalTensorSquare_sg8067
-- name    : OAI.UniversalTensorSquare.sg8067
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T22:46:37.9245+00:00
-- url     : https://prove2.me/theorems/5871ff9b-8541-4799-a0d5-abc669d77c49
-- title:
--   OAI.UniversalTensorSquare.sg8067: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sg8067` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes18.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes18.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sg8067 : RowSquare [3,3,2,2,2,2,1,1,1,1,1,1,1] [8,4,3,3,3]
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.sg40908`, `OAI.UniversalTensorSquare.sg40910`, `OAI.UniversalTensorSquare.sg40911`, `OAI.UniversalTensorSquare.sg41043`, `OAI.UniversalTensorSquare.sg41052`, `OAI.UniversalTensorSquare.sg41054`, `OAI.UniversalTensorSquare.sg41055`, `OAI.UniversalTensorSquare.sg41134`, `OAI.UniversalTensorSquare.sg41143`, `OAI.UniversalTensorSquare.sg41145`, `OAI.UniversalTensorSquare.sg41146`, `OAI.UniversalTensorSquare.sg41164`, `OAI.UniversalTensorSquare.sg41168`, `OAI.UniversalTensorSquare.sg41170` and `OAI.UniversalTensorSquare.sg41171` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes18.lean (declaration OAI.UniversalTensorSquare.sg8067)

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

lemma sg8067 : RowSquare [3,3,2,2,2,2,1,1,1,1,1,1,1] [8,4,3,3,3] := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
