-- Prove2me | Theorems.hex_58.hex_a3.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_5_0_mem_eu
-- name    : OAI.AtomicTriangular.FiniteCertificate.tr1_5_0_mem_eu
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T13:22:49.555206+00:00
-- url     : https://prove2.me/theorems/58a32213-2b98-4640-b5d9-f4918638dcd2
-- title:
--   OAI.AtomicTriangular.FiniteCertificate.tr1_5_0_mem_eu: intermediate lemma from OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.AtomicTriangular.universal_energy_minimum`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.AtomicTriangular.FiniteCertificate.tr1_5_0_mem` of [lean/OAI/Analysis/Triangular/Taylor/TaylorRows15.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorRows15.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.AtomicTriangular.FiniteCertificate`, with `open scoped BigOperators`, `open Construction AtomicTriangular.Interval`):
--
--   ```lean
--   lemma tr1_5_0_mem_eu (l : Fin 21) (r : Fin 8) : (tr1_5_0 l r).Mem (taylorRow 1 (nearNode 5) (nearDisplacement 5 0) l.val r)
--   ```
--
--   **Definitions.** The statement is written with `OAI.AtomicTriangular.Interval.RI.Mem` (definitions bundle `OAIQ334E000` of this split); `OAI.AtomicTriangular.Construction.nearDisplacement`, `OAI.AtomicTriangular.Construction.taylorRow` and `OAI.AtomicTriangular.FiniteCertificate.nearNode` (definitions bundle `OAIQ334E011` of this split); `OAI.AtomicTriangular.FiniteCertificate.tr1_5_0` (definitions bundle `OAIQ334E012` of this split).
--
--   **Used by.** The proof of `OAI.AtomicTriangular.FiniteCertificate.ordinary_sign_1_5_0_eu` of this split imports it.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorRows15.lean (declaration OAI.AtomicTriangular.FiniteCertificate.tr1_5_0_mem)

import Mathlib
import Definitions.hex_37.hex_15.Def_OAIQ334E011
import Definitions.hex_de.hex_bb.Def_OAIQ334E012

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

lemma tr1_5_0_mem_eu (l : Fin 21) (r : Fin 8) : (tr1_5_0 l r).Mem (taylorRow 1 (nearNode 5) (nearDisplacement 5 0) l.val r) := by
  sorry
end AtomicTriangular.FiniteCertificate
end

end OAI
end
