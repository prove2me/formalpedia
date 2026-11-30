-- Prove2me | Theorems.hex_da.hex_ac.Thm_OAI_Laughlin_Spin_source_fourBody_local_orthonormal_s50
-- name    : OAI.Laughlin.Spin.source_fourBody_local_orthonormal_s50
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-31T20:49:07.131473+00:00
-- url     : https://prove2.me/theorems/daac5516-c9f3-44d9-866d-6cd2b08d43d1
-- title:
--   OAI.Laughlin.Spin.source_fourBody_local_orthonormal_s50: intermediate lemma from OpenAI, A Fock-space inequality and the Laughlin spectral gap
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Laughlin.planar_gap`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A Fock-space inequality and the Laughlin spectral gap*, OpenAI Math Release, September 24, 2026, result family 269, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Laughlin.Spin.source_fourBody_local_orthonormal` of [lean/OAI/Analysis/Laughlin/FourBody/BesselAllowance.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/Laughlin/FourBody/BesselAllowance.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Laughlin.Spin`, with `open scoped BigOperators`):
--
--   ```lean
--   theorem source_fourBody_local_orthonormal_s50 (Q D : ℕ) (hQ : D+2 ≤ Q)
--       (r s : OddPairLabel D) :
--       (∑ b : LocalFourIndex D,
--         fourBodyCoefficient Q (oddPairDeficit r) D D b.val.1.val b.val.2.1.val b.val.2.2.val *
--         fourBodyCoefficient Q (oddPairDeficit s) D D b.val.1.val b.val.2.1.val b.val.2.2.val) =
--         if r = s then 1 else 0
--   ```
--
--   **Definitions.** The statement is written with `OAI.Laughlin.Spin.LocalFourIndex` and `OAI.Laughlin.Spin.OddPairLabel` (definitions bundle `OAIQ050L006` of this split); `OAI.Laughlin.Spin.fourBodyCoefficient` (definitions bundle `OAIQ050L010` of this split); `OAI.Laughlin.Spin.oddPairDeficit` (definitions bundle `OAIQ050L012` of this split).
--
--   **Used by.** The proof of `OAI.Laughlin.Fock.physical_fourBody_total_bessel_haar_allowance_s50` of this split imports it.
-- source:
--   OpenAI, A Fock-space inequality and the Laughlin spectral gap, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 269; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/Laughlin/FourBody/BesselAllowance.lean (declaration OAI.Laughlin.Spin.source_fourBody_local_orthonormal)

import Mathlib
import Definitions.hex_01.hex_e5.Def_OAIQ050L010
import Definitions.hex_8a.hex_bc.Def_OAIQ050L012

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Spin
open scoped BigOperators

theorem source_fourBody_local_orthonormal_s50 (Q D : ℕ) (hQ : D+2 ≤ Q)
    (r s : OddPairLabel D) :
    (∑ b : LocalFourIndex D,
      fourBodyCoefficient Q (oddPairDeficit r) D D b.val.1.val b.val.2.1.val b.val.2.2.val *
      fourBodyCoefficient Q (oddPairDeficit s) D D b.val.1.val b.val.2.1.val b.val.2.2.val) =
      if r = s then 1 else 0 := by
  sorry

end Laughlin.Spin

end OAI
end
