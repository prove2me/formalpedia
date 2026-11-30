-- Prove2me | Theorems.hex_96.hex_06.Thm_OAI_SharpPlanar_rowTable_bounds_g
-- name    : OAI.SharpPlanar.rowTable_bounds_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-09T20:53:17.495442+00:00
-- url     : https://prove2.me/theorems/9606cbe9-1af1-499f-a08e-27c6551d67df
-- title:
--   OAI.SharpPlanar.rowTable_bounds_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.rowTable_bounds` of [lean/OAI/Analysis/PlanarPacking/CanonicalRows.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/CanonicalRows.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar`, with `open scoped BigOperators ComplexConjugate ENNReal`, `open MeasureTheory`, `open IntegerBasis`):
--
--   ```lean
--   theorem rowTable_bounds_g : rowTable 0 < 28 ∧ rowTable 4 < 28/100 ∧
--       rowTable 16 < 15/1000 ∧ rowTable 100 < 5/10^10
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.rowTable` (definitions bundle `OAIQ098G379` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Numerical.exterior_exterior_norm_g` and `OAI.SharpPlanar.Numerical.finiteA_bijective_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/CanonicalRows.lean (declaration OAI.SharpPlanar.rowTable_bounds)

import Mathlib
import Definitions.hex_f0.hex_76.Def_OAIQ098G379

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory

namespace SharpPlanar
open IntegerBasis

theorem rowTable_bounds_g : rowTable 0 < 28 ∧ rowTable 4 < 28/100 ∧
    rowTable 16 < 15/1000 ∧ rowTable 100 < 5/10^10 := by
  sorry
end SharpPlanar

end OAI
end
