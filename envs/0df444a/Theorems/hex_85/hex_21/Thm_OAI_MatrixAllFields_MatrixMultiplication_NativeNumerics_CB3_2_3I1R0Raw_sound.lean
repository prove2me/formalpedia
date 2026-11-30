-- Prove2me | Theorems.hex_85.hex_21.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CB3_2_3I1R0Raw_sound
-- name    : OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CB3_2_3I1R0Raw_sound
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-11T13:38:47.168469+00:00
-- url     : https://prove2.me/theorems/85216f22-29d1-4b6d-872a-1e4f0e9c39a5
-- title:
--   OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CB3_2_3I1R0Raw_sound: intermediate lemma from OpenAI, Staggered extraction for exact matrix multiplication over every field
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.MatrixAllFields.MatrixMultiplication.AllFieldMain.omega_lt_source_constant`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Staggered extraction for exact matrix multiplication over every field*, OpenAI Math Release, September 24, 2026, result family 107, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CB3_2_3I1R0Raw_sound` of [lean/OAI/LinearAlgebra/MatrixFields/CapacityB/CapB3_2_3I1.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/LinearAlgebra/MatrixFields/CapacityB/CapB3_2_3I1.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics`, with `open scoped BigOperators Topology Polynomial`, `open AllFieldParameters AllFieldHistory AllFieldCertificates AllFieldCertificates.Replay`, `open AllFieldInitialEntropyCertificate AllFieldNativeCapacity`, `open scoped BigOperators`):
--
--   ```lean
--   lemma CB3_2_3I1R0Raw_sound (a : Fin 6) :
--       (CB3_2_3I1R0Raw a).Encloses (CB3_2_3I1R0Value a)
--   ```
--
--   **Definitions.** The statement is written with `OAI.MatrixAllFields.MatrixMultiplication.AllFieldCertificates.Ball.Encloses` (definitions bundle `OAIQ254M000` of this split); `OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CB3_2_3I1R0Value` (definitions bundle `OAIQ254M004` of this split); `OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CB3_2_3I1R0Raw` (definitions bundle `OAIQ254M010` of this split).
--
--   **Used by.** The proofs of `OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CB3_2_3I1R0MassTerm_sound` and `OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CB3_2_3I1ResidualEntropies_sound` of this split import it.
-- source:
--   OpenAI, Staggered extraction for exact matrix multiplication over every field, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 107; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Staggered-extraction-for-exact-matrix-multiplication-over-every-field-September-24-2026/Staggered-extraction-for-exact-matrix-multiplication-over-every-field-September-24-2026.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/LinearAlgebra/MatrixFields/CapacityB/CapB3_2_3I1.lean (declaration OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CB3_2_3I1R0Raw_sound)

import Mathlib
import Definitions.hex_27.hex_8b.Def_OAIQ254M010

section

attribute [-instance] _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldConstructionData.tagsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldFinalState.wordsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.tagsFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

section
noncomputable section
namespace MatrixMultiplication.NativeNumerics
open AllFieldParameters AllFieldHistory AllFieldCertificates AllFieldCertificates.Replay
open AllFieldInitialEntropyCertificate AllFieldNativeCapacity
open scoped BigOperators
lemma CB3_2_3I1R0Raw_sound (a : Fin 6) :
    (CB3_2_3I1R0Raw a).Encloses (CB3_2_3I1R0Value a) := by
  sorry

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end
