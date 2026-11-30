-- Prove2me | Theorems.hex_ae.hex_02.Thm_OAI_AtomicTriangular_FiniteCertificate_plusBlockBox_mem_eu
-- name    : OAI.AtomicTriangular.FiniteCertificate.plusBlockBox_mem_eu
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T12:59:28.941724+00:00
-- url     : https://prove2.me/theorems/ae029515-b5fe-4f66-b7eb-2e211ee6a9e6
-- title:
--   OAI.AtomicTriangular.FiniteCertificate.plusBlockBox_mem_eu: intermediate lemma from OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.AtomicTriangular.universal_energy_minimum`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.AtomicTriangular.FiniteCertificate.plusBlockBox_mem` of [lean/OAI/Analysis/Triangular/Certificate/Inverse.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Certificate/Inverse.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.AtomicTriangular.FiniteCertificate`, with `open scoped BigOperators`, `open Construction AtomicTriangular.Interval AtomicTriangular.MatrixBounds Matrix`):
--
--   ```lean
--   lemma plusBlockBox_mem_eu (i j : Fin 20) : (plusBlockBox i j).Mem ((1 + Construction.R) i j)
--   ```
--
--   **Definitions.** The statement is written with `OAI.AtomicTriangular.Interval.RI.Mem` (definitions bundle `OAIQ334E000` of this split); `OAI.AtomicTriangular.Construction.R` (definitions bundle `OAIQ334E006` of this split); `OAI.AtomicTriangular.FiniteCertificate.plusBlockBox` (definitions bundle `OAIQ334E009` of this split).
--
--   **Used by.** The proofs of `OAI.AtomicTriangular.Construction.actualFiniteError_equations_eu`, `OAI.AtomicTriangular.Construction.actualTail_full_equations_eu`, `OAI.AtomicTriangular.Construction.correctionFinite_small_eu`, `OAI.AtomicTriangular.Construction.correctionTail_small_eu`, `OAI.AtomicTriangular.Construction.finiteApprox_norm_eu`, `OAI.AtomicTriangular.Construction.finiteSolution_equations_eu` and `OAI.AtomicTriangular.FiniteCertificate.spectrumBox_mem_eu` of this split import it.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Certificate/Inverse.lean (declaration OAI.AtomicTriangular.FiniteCertificate.plusBlockBox_mem)

import Mathlib
import Definitions.hex_29.hex_38.Def_OAIQ334E009

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval AtomicTriangular.MatrixBounds Matrix
lemma plusBlockBox_mem_eu (i j : Fin 20) : (plusBlockBox i j).Mem ((1 + Construction.R) i j) := by
  sorry

end AtomicTriangular.FiniteCertificate
end

end OAI
end
