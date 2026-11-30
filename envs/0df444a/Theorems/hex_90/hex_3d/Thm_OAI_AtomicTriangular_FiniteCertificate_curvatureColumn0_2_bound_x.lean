-- Prove2me | Theorems.hex_90.hex_3d.Thm_OAI_AtomicTriangular_FiniteCertificate_curvatureColumn0_2_bound_x
-- name    : OAI.AtomicTriangular.FiniteCertificate.curvatureColumn0_2_bound_x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T04:19:07.437195+00:00
-- url     : https://prove2.me/theorems/903d62ed-e5d3-438c-81b4-20d8ad544204
-- title:
--   OAI.AtomicTriangular.FiniteCertificate.curvatureColumn0_2_bound_x: intermediate lemma from OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.AtomicTriangular.sharp_gaussian_minorants_atomic`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.AtomicTriangular.FiniteCertificate.curvatureColumn0_2_bound` of [lean/OAI/Analysis/Triangular/Construction/CurvatureSums.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Construction/CurvatureSums.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.AtomicTriangular.FiniteCertificate`, with `open scoped BigOperators`, `open Construction AtomicTriangular.Interval Complex`):
--
--   ```lean
--   lemma curvatureColumn0_2_bound_x (c : Fin 22) : rawCurvatureColumn 0 (curvaturePoint 2) c < (23561/1000:ℝ)
--   ```
--
--   **Definitions.** The statement is written with `OAI.AtomicTriangular.Construction.curvaturePoint` and `OAI.AtomicTriangular.Construction.rawCurvatureColumn` (definitions bundle `OAIQ257X011` of this split).
--
--   **Used by.** The proof of `OAI.AtomicTriangular.Construction.finiteCurvatureCap_bound_x` of this split imports it.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Construction/CurvatureSums.lean (declaration OAI.AtomicTriangular.FiniteCertificate.curvatureColumn0_2_bound)

import Mathlib
import Definitions.hex_5e.hex_2d.Def_OAIQ257X011

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma curvatureColumn0_2_bound_x (c : Fin 22) : rawCurvatureColumn 0 (curvaturePoint 2) c < (23561/1000:ℝ) := by
  sorry
end AtomicTriangular.FiniteCertificate
end

end OAI
end
