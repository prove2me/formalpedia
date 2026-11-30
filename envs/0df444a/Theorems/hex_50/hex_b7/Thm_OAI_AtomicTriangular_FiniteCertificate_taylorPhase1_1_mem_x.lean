-- Prove2me | Theorems.hex_50.hex_b7.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorPhase1_1_mem_x
-- name    : OAI.AtomicTriangular.FiniteCertificate.taylorPhase1_1_mem_x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T04:38:41.291898+00:00
-- url     : https://prove2.me/theorems/50b70e79-a9fe-4fee-b141-13ce2c68e94e
-- title:
--   OAI.AtomicTriangular.FiniteCertificate.taylorPhase1_1_mem_x: intermediate lemma from OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.AtomicTriangular.sharp_gaussian_minorants_atomic`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.AtomicTriangular.FiniteCertificate.taylorPhase1_1_mem` of [lean/OAI/Analysis/Triangular/Taylor/TaylorPhase.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorPhase.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.AtomicTriangular.FiniteCertificate`, with `open scoped BigOperators`, `open Construction AtomicTriangular.Interval Complex`):
--
--   ```lean
--   lemma taylorPhase1_1_mem_x (j : Fin 31) : (taylorPhase1_1 j).Mem (taylorPhase 1 1 (frequency j))
--   ```
--
--   **Definitions.** The statement is written with `OAI.AtomicTriangular.Interval.CI.Mem` (definitions bundle `OAIQ257X000` of this split); `OAI.AtomicTriangular.Construction.taylorPhase` (definitions bundle `OAIQ257X008` of this split); `OAI.AtomicTriangular.FiniteCertificate.taylorPhase1_1` (definitions bundle `OAIQ257X020` of this split); `OAI.AtomicTriangular.Construction.frequency` (the published bundle `Def_AtomicGaussian`).
--
--   **Used by.** The proofs of `OAI.AtomicTriangular.FiniteCertificate.remainderBox_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.remainderData0_11_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.remainderData1_10_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.remainderData2_10_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.remainderData2_11_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.remainderData3_10_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.remainderData4_11_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.taylorExp1_1_12_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.taylorExp1_1_13_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.taylorExp1_1_1_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.taylorNormTable_mem_x` and `OAI.AtomicTriangular.FiniteCertificate.taylorWaveBox_mem_x` of this split import it.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorPhase.lean (declaration OAI.AtomicTriangular.FiniteCertificate.taylorPhase1_1_mem)

import Mathlib
import Definitions.hex_ad.hex_0d.Def_AtomicGaussian
import Definitions.hex_9d.hex_22.Def_OAIQ257X008
import Definitions.hex_01.hex_03.Def_OAIQ257X020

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
lemma taylorPhase1_1_mem_x (j : Fin 31) : (taylorPhase1_1 j).Mem (taylorPhase 1 1 (frequency j)) := by
  sorry

end AtomicTriangular.FiniteCertificate
end

end OAI
end
