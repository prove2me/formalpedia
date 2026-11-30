-- Prove2me | Theorems.hex_c2.hex_e1.Thm_OAI_SharpPlanar_lambda_sq_antitone_g
-- name    : OAI.SharpPlanar.lambda_sq_antitone_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-07T19:31:12.568214+00:00
-- url     : https://prove2.me/theorems/c2e14c02-504a-4461-a858-60375efd74b2
-- title:
--   OAI.SharpPlanar.lambda_sq_antitone_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.lambda_sq_antitone` of [lean/OAI/Analysis/PlanarPacking/CanonicalRows.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/CanonicalRows.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar`, with `open scoped BigOperators ComplexConjugate ENNReal`, `open MeasureTheory`):
--
--   ```lean
--   lemma lambda_sq_antitone_g {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
--       ‖lambda t‖^2 ≤ ‖lambda s‖^2
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.lambda` (definitions bundle `OAIQ098G001` of this split).
--
--   **Used by.** The proof of `OAI.SharpPlanar.piece_kernel_bounds_g` of this split imports it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/CanonicalRows.lean (declaration OAI.SharpPlanar.lambda_sq_antitone)

import Mathlib
import Definitions.hex_51.hex_28.Def_OAIQ098G001

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory

namespace SharpPlanar

lemma lambda_sq_antitone_g {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖lambda t‖^2 ≤ ‖lambda s‖^2 := by
  sorry

end SharpPlanar

end OAI
end
