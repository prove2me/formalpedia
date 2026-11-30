-- Prove2me | Theorems.hex_4e.hex_51.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorWaveBox_mem_x
-- name    : OAI.AtomicTriangular.FiniteCertificate.taylorWaveBox_mem_x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T04:45:35.36032+00:00
-- url     : https://prove2.me/theorems/4e51d8d6-652c-420b-a3e2-17a9412c06c6
-- title:
--   OAI.AtomicTriangular.FiniteCertificate.taylorWaveBox_mem_x: intermediate lemma from OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.AtomicTriangular.sharp_gaussian_minorants_atomic`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.AtomicTriangular.FiniteCertificate.taylorWaveBox_mem` of [lean/OAI/Analysis/Triangular/Taylor/TaylorWave.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorWave.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.AtomicTriangular.FiniteCertificate`, with `open scoped BigOperators`, `open Construction AtomicTriangular.Interval Complex`):
--
--   ```lean
--   lemma taylorWaveBox_mem_x (q br : Fin 2) (n : Fin 7) (l : Fin 21) (j : Fin 31) :
--       (taylorWaveBox q br n l j).Mem (taylorWave q br (nearNode n) l.val (frequency j))
--   ```
--
--   **Definitions.** The statement is written with `OAI.AtomicTriangular.Interval.CI.Mem` (definitions bundle `OAIQ257X000` of this split); `OAI.AtomicTriangular.Construction.taylorWave` and `OAI.AtomicTriangular.FiniteCertificate.nearNode` (definitions bundle `OAIQ257X011` of this split); `OAI.AtomicTriangular.FiniteCertificate.taylorWaveBox` (definitions bundle `OAIQ257X025` of this split); `OAI.AtomicTriangular.Construction.frequency` (the published bundle `Def_AtomicGaussian`).
--
--   **Used by.** The proofs of `OAI.AtomicTriangular.FiniteCertificate.taylorRowBox_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw0_0_0_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw0_0_1_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw0_0_2_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw0_0_4_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw0_0_5_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw0_0_6_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw0_1_0_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw0_1_2_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw0_1_3_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw0_1_4_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw0_1_5_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw0_1_6_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw0_1_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw1_0_0_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw1_0_1_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw1_0_2_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw1_0_3_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw1_0_4_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw1_0_5_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw1_0_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw1_1_0_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw1_1_1_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw1_1_2_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw1_1_3_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw1_1_4_mem_x`, `OAI.AtomicTriangular.FiniteCertificate.tw1_1_5_mem_x` and `OAI.AtomicTriangular.FiniteCertificate.tw1_1_mem_x` of this split import it.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorWave.lean (declaration OAI.AtomicTriangular.FiniteCertificate.taylorWaveBox_mem)

import Mathlib
import Definitions.hex_ad.hex_0d.Def_AtomicGaussian
import Definitions.hex_5e.hex_2d.Def_OAIQ257X011
import Definitions.hex_e0.hex_6a.Def_OAIQ257X025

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
lemma taylorWaveBox_mem_x (q br : Fin 2) (n : Fin 7) (l : Fin 21) (j : Fin 31) :
    (taylorWaveBox q br n l j).Mem (taylorWave q br (nearNode n) l.val (frequency j)) := by
  sorry

end AtomicTriangular.FiniteCertificate
end

end OAI
end
