-- Prove2me | Theorems.hex_c5.hex_49.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_3_0_mem_x
-- name    : OAI.AtomicTriangular.FiniteCertificate.tr0_3_0_mem_x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T04:28:28.978595+00:00
-- url     : https://prove2.me/theorems/c549c7cb-48a1-4367-83b5-4a0df7b65f58
-- title:
--   OAI.AtomicTriangular.FiniteCertificate.tr0_3_0_mem_x: intermediate lemma from OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.AtomicTriangular.sharp_gaussian_minorants_atomic`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.AtomicTriangular.FiniteCertificate.tr0_3_0_mem` of [lean/OAI/Analysis/Triangular/Taylor/TaylorRows03.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorRows03.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.AtomicTriangular.FiniteCertificate`, with `open scoped BigOperators`, `open Construction AtomicTriangular.Interval`):
--
--   ```lean
--   lemma tr0_3_0_mem_x (l : Fin 21) (r : Fin 8) : (tr0_3_0 l r).Mem (taylorRow 0 (nearNode 3) (nearDisplacement 3 0) l.val r)
--   ```
--
--   **Definitions.** The statement is written with `OAI.AtomicTriangular.Interval.RI.Mem` (definitions bundle `OAIQ257X000` of this split); `OAI.AtomicTriangular.Construction.nearDisplacement`, `OAI.AtomicTriangular.Construction.taylorRow` and `OAI.AtomicTriangular.FiniteCertificate.nearNode` (definitions bundle `OAIQ257X011` of this split); `OAI.AtomicTriangular.FiniteCertificate.tr0_3_0` (definitions bundle `OAIQ257X013` of this split).
--
--   **Used by.** The proof of `OAI.AtomicTriangular.FiniteCertificate.ordinary_sign_0_3_0_x` of this split imports it.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorRows03.lean (declaration OAI.AtomicTriangular.FiniteCertificate.tr0_3_0_mem)

import Mathlib
import Definitions.hex_5e.hex_2d.Def_OAIQ257X011
import Definitions.hex_9b.hex_6e.Def_OAIQ257X013

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr0_3_0_mem_x (l : Fin 21) (r : Fin 8) : (tr0_3_0 l r).Mem (taylorRow 0 (nearNode 3) (nearDisplacement 3 0) l.val r) := by
  sorry
end AtomicTriangular.FiniteCertificate
end

end OAI
end
