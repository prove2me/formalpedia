-- Prove2me | Theorems.hex_65.hex_5c.Thm_OAI_AtomicTriangular_FiniteCertificate_remainderData2_10_calc_eu
-- name    : OAI.AtomicTriangular.FiniteCertificate.remainderData2_10_calc_eu
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T21:02:53.442303+00:00
-- url     : https://prove2.me/theorems/655c1a7a-7b35-485d-bcd3-948e554986ee
-- title:
--   OAI.AtomicTriangular.FiniteCertificate.remainderData2_10_calc_eu: intermediate lemma from OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.AtomicTriangular.universal_energy_minimum`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.AtomicTriangular.FiniteCertificate.remainderData2_10_calc` of [lean/OAI/Analysis/Triangular/Signs/RemainderData2.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Signs/RemainderData2.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.AtomicTriangular.FiniteCertificate`, with `open scoped BigOperators`, `open Construction AtomicTriangular.Interval Complex`):
--
--   ```lean
--   lemma remainderData2_10_calc_eu (j : Fin 31) : remainderBox 1 0 2 j (taylorNormTable 1 0 j)=remainderData2_10 j
--   ```
--
--   **Definitions.** The statement is written with `OAI.AtomicTriangular.Interval.RI` (definitions bundle `OAIQ334E000` of this split); `OAI.AtomicTriangular.FiniteCertificate.taylorNormTable` (definitions bundle `OAIQ334E019` of this split); `OAI.AtomicTriangular.FiniteCertificate.remainderData2_10` (definitions bundle `OAIQ334E020` of this split); `OAI.AtomicTriangular.FiniteCertificate.remainderBox` (definitions bundle `OAIQ334E021` of this split).
--
--   **Used by.** The proof of `OAI.AtomicTriangular.FiniteCertificate.remainderColumns2_0_bound_eu` of this split imports it.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Signs/RemainderData2.lean (declaration OAI.AtomicTriangular.FiniteCertificate.remainderData2_10_calc)

import Mathlib
import Definitions.hex_66.hex_bb.Def_OAIQ334E021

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
lemma remainderData2_10_calc_eu (j : Fin 31) : remainderBox 1 0 2 j (taylorNormTable 1 0 j)=remainderData2_10 j := by
  sorry
end AtomicTriangular.FiniteCertificate
end

end OAI
end
