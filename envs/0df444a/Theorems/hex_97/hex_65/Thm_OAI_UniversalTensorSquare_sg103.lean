-- Prove2me | Theorems.hex_97.hex_65.Thm_OAI_UniversalTensorSquare_sg103
-- name    : OAI.UniversalTensorSquare.sg103
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-11T20:27:21.124434+00:00
-- url     : https://prove2.me/theorems/97654a3e-3b96-4dca-b82b-12b5c136b5b9
-- title:
--   OAI.UniversalTensorSquare.sg103: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sg103` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupLocalLeaves.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupLocalLeaves.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sg103 : RowSquare [4,2] [6]
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.degreeTree43_309All`, `OAI.UniversalTensorSquare.degreeTree43_314All`, `OAI.UniversalTensorSquare.degreeTreeAll43`, `OAI.UniversalTensorSquare.sg12283`, `OAI.UniversalTensorSquare.sg12310`, `OAI.UniversalTensorSquare.sg12314`, `OAI.UniversalTensorSquare.sg12325`, `OAI.UniversalTensorSquare.sg12327`, `OAI.UniversalTensorSquare.sg12330`, `OAI.UniversalTensorSquare.sg19574`, `OAI.UniversalTensorSquare.sg19623`, `OAI.UniversalTensorSquare.sg21331`, `OAI.UniversalTensorSquare.sg27650`, `OAI.UniversalTensorSquare.sg27652`, `OAI.UniversalTensorSquare.sg27654`, `OAI.UniversalTensorSquare.sg27656`, `OAI.UniversalTensorSquare.sg27657`, `OAI.UniversalTensorSquare.sg27658`, `OAI.UniversalTensorSquare.sg27659`, `OAI.UniversalTensorSquare.sg27714`, `OAI.UniversalTensorSquare.sg27716`, `OAI.UniversalTensorSquare.sg27717`, `OAI.UniversalTensorSquare.sg27764`, `OAI.UniversalTensorSquare.sg27766`, `OAI.UniversalTensorSquare.sg27767`, `OAI.UniversalTensorSquare.sg27803` and `OAI.UniversalTensorSquare.sg27806` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupLocalLeaves.lean (declaration OAI.UniversalTensorSquare.sg103)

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

lemma sg103 : RowSquare [4,2] [6] := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
