-- Prove2me | Theorems.hex_bd.hex_d6.Thm_OAI_AtomicTriangular_FiniteCertificate_exceptional_sign_3_eu
-- name    : OAI.AtomicTriangular.FiniteCertificate.exceptional_sign_3_eu
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T13:13:04.804616+00:00
-- url     : https://prove2.me/theorems/bdd6b2cd-76af-4fa1-94f3-b399fcbafdc9
-- title:
--   OAI.AtomicTriangular.FiniteCertificate.exceptional_sign_3_eu: intermediate lemma from OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.AtomicTriangular.universal_energy_minimum`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.AtomicTriangular.FiniteCertificate.exceptional_sign_3` of [lean/OAI/Analysis/Triangular/Signs/ExceptionalSign3.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Signs/ExceptionalSign3.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.AtomicTriangular.FiniteCertificate`, with `open scoped BigOperators`, `open Construction AtomicTriangular.Interval`):
--
--   ```lean
--   lemma exceptional_sign_3_eu (e : Fin 8 → ℝ) (he : ParameterPolytope e)
--       {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
--       (27/1000:ℝ) < exceptionalValue 3 e τ
--   ```
--
--   **Definitions.** The statement is written with `OAI.AtomicTriangular.Construction.ParameterPolytope` and `OAI.AtomicTriangular.Construction.exceptionalValue` (definitions bundle `OAIQ334E011` of this split).
--
--   **Used by.** The proof of `OAI.AtomicTriangular.Construction.exceptional_rational_comparison_eu` of this split imports it.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Signs/ExceptionalSign3.lean (declaration OAI.AtomicTriangular.FiniteCertificate.exceptional_sign_3)

import Mathlib
import Definitions.hex_37.hex_15.Def_OAIQ334E011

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
lemma exceptional_sign_3_eu (e : Fin 8 → ℝ) (he : ParameterPolytope e)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    (27/1000:ℝ) < exceptionalValue 3 e τ := by
  sorry
end AtomicTriangular.FiniteCertificate
end

end OAI
end
