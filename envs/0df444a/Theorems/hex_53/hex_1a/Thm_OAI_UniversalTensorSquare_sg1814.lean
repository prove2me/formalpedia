-- Prove2me | Theorems.hex_53.hex_1a.Thm_OAI_UniversalTensorSquare_sg1814
-- name    : OAI.UniversalTensorSquare.sg1814
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-11T21:38:48.192191+00:00
-- url     : https://prove2.me/theorems/531a20ff-c2f6-40a2-8c66-a5f0897b0e33
-- title:
--   OAI.UniversalTensorSquare.sg1814: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sg1814` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes3.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes3.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sg1814 : RowSquare [6,4,1,1] [3,3,1,1,1,1,1,1]
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.degreeTree43_258All`, `OAI.UniversalTensorSquare.degreeTree43_259All`, `OAI.UniversalTensorSquare.degreeTree43_263All`, `OAI.UniversalTensorSquare.degreeTree43_340All`, `OAI.UniversalTensorSquare.degreeTree43_372All`, `OAI.UniversalTensorSquare.degreeTree43_377All`, `OAI.UniversalTensorSquare.degreeTree43_432All`, `OAI.UniversalTensorSquare.degreeTree43_492All`, `OAI.UniversalTensorSquare.degreeTree43_549All`, `OAI.UniversalTensorSquare.degreeTree43_551All`, `OAI.UniversalTensorSquare.degreeTree62_725All`, `OAI.UniversalTensorSquare.degreeTree62_802All`, `OAI.UniversalTensorSquare.degreeTree62_861All`, `OAI.UniversalTensorSquare.degreeTree62_912All`, `OAI.UniversalTensorSquare.sg23390`, `OAI.UniversalTensorSquare.sg23506`, `OAI.UniversalTensorSquare.sg26993`, `OAI.UniversalTensorSquare.sg37756`, `OAI.UniversalTensorSquare.sg37759` and `OAI.UniversalTensorSquare.sg37761` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes3.lean (declaration OAI.UniversalTensorSquare.sg1814)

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

lemma sg1814 : RowSquare [6,4,1,1] [3,3,1,1,1,1,1,1] := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
