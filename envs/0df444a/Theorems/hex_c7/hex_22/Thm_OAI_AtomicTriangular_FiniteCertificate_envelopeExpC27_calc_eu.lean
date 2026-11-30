-- Prove2me | Theorems.hex_c7.hex_22.Thm_OAI_AtomicTriangular_FiniteCertificate_envelopeExpC27_calc_eu
-- name    : OAI.AtomicTriangular.FiniteCertificate.envelopeExpC27_calc_eu
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T11:41:51.837171+00:00
-- url     : https://prove2.me/theorems/c722f539-4dd5-4a20-b6e9-1a7059783d8f
-- title:
--   OAI.AtomicTriangular.FiniteCertificate.envelopeExpC27_calc_eu: intermediate lemma from OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.AtomicTriangular.universal_energy_minimum`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.AtomicTriangular.FiniteCertificate.envelopeExpC27_calc` of [lean/OAI/Analysis/Triangular/Envelope/EnvelopePsiC.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Envelope/EnvelopePsiC.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.AtomicTriangular.FiniteCertificate`, with `open scoped BigOperators`, `open Construction AtomicTriangular.Interval Complex`):
--
--   ```lean
--   lemma envelopeExpC27_calc_eu (j : Fin 31) : (CI.ofReal (((envelopePhase10 j).re.neg).neg.mul (RI.point 27))).exp.re=envelopeExpC27 j
--   ```
--
--   **Definitions.** The statement is written with `OAI.AtomicTriangular.Interval.RI`, `OAI.AtomicTriangular.Interval.CI.exp`, `OAI.AtomicTriangular.Interval.CI.ofReal`, `OAI.AtomicTriangular.Interval.CI`, `OAI.AtomicTriangular.Interval.RI.mul`, `OAI.AtomicTriangular.Interval.RI.neg` and `OAI.AtomicTriangular.Interval.RI.point` (definitions bundle `OAIQ334E000` of this split); `OAI.AtomicTriangular.FiniteCertificate.envelopeExpC27` and `OAI.AtomicTriangular.FiniteCertificate.envelopePhase10` (definitions bundle `OAIQ334E005` of this split).
--
--   **Used by.** The proof of `OAI.AtomicTriangular.FiniteCertificate.psiC27_mem_eu` of this split imports it.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Envelope/EnvelopePsiC.lean (declaration OAI.AtomicTriangular.FiniteCertificate.envelopeExpC27_calc)

import Mathlib
import Definitions.hex_7e.hex_ea.Def_OAIQ334E005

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
lemma envelopeExpC27_calc_eu (j : Fin 31) : (CI.ofReal (((envelopePhase10 j).re.neg).neg.mul (RI.point 27))).exp.re=envelopeExpC27 j := by
  sorry
end AtomicTriangular.FiniteCertificate
end

end OAI
end
