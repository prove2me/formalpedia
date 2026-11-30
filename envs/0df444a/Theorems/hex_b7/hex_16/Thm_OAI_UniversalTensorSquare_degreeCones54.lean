-- Prove2me | Theorems.hex_b7.hex_16.Thm_OAI_UniversalTensorSquare_degreeCones54
-- name    : OAI.UniversalTensorSquare.degreeCones54
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-13T13:37:15.067194+00:00
-- url     : https://prove2.me/theorems/b716f85f-7d68-4e03-a6a2-6eab5610263c
-- title:
--   OAI.UniversalTensorSquare.degreeCones54: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.degreeCones54` of [lean/OAI/RepresentationTheory/UniversalSquare/Finite/NumericalDegree54.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Finite/NumericalDegree54.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Balance Saxl.Columns`):
--
--   ```lean
--   lemma degreeCones54 : ∀ q ∈ degreeQs54, ∀ μ : YoungDiagram, μ.card = 54 →
--       RowsDom μ.rowLens q → SquareOccurs (candidate 8 4 1) μ
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowsDom` (definitions bundle `OAIQ259US001` of this split); `OAI.UniversalTensorSquare.degreeQs54` (definitions bundle `OAIQ259US002` of this split); `OAI.UniversalTensorSquare.SquareOccurs` and `OAI.UniversalTensorSquare.candidate` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proof of `OAI.UniversalTensorSquare.degree_pos54` of this split imports it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Finite/NumericalDegree54.lean (declaration OAI.UniversalTensorSquare.degreeCones54)

import Mathlib
import Definitions.hex_3a.hex_91.Def_OAIQ259US002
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
open Saxl Saxl.Balance Saxl.Columns

lemma degreeCones54 : ∀ q ∈ degreeQs54, ∀ μ : YoungDiagram, μ.card = 54 →
    RowsDom μ.rowLens q → SquareOccurs (candidate 8 4 1) μ := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
