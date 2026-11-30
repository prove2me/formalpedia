-- Prove2me | Theorems.hex_58.hex_2e.Thm_OAI_UniversalTensorSquare_sg5864
-- name    : OAI.UniversalTensorSquare.sg5864
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T22:23:14.991198+00:00
-- url     : https://prove2.me/theorems/582ef940-a14f-439c-8554-d00605a94a94
-- title:
--   OAI.UniversalTensorSquare.sg5864: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sg5864` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes13.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes13.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sg5864 : RowSquare [4,4,2,1,1,1,1,1,1,1,1,1] [6,4,3,3,3]
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.degreeTree43_471All`, `OAI.UniversalTensorSquare.sg29688`, `OAI.UniversalTensorSquare.sg30421`, `OAI.UniversalTensorSquare.sg30422`, `OAI.UniversalTensorSquare.sg30561` and `OAI.UniversalTensorSquare.sg30582` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes13.lean (declaration OAI.UniversalTensorSquare.sg5864)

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

lemma sg5864 : RowSquare [4,4,2,1,1,1,1,1,1,1,1,1] [6,4,3,3,3] := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
