-- Prove2me | Theorems.hex_ae.hex_6c.Thm_OAI_SharpPlanar_IntegerIntervals_le_ceil_mul_g
-- name    : OAI.SharpPlanar.IntegerIntervals.le_ceil_mul_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-07T16:17:49.187933+00:00
-- url     : https://prove2.me/theorems/ae6c47b5-2552-4a4a-9737-82a22648cae9
-- title:
--   OAI.SharpPlanar.IntegerIntervals.le_ceil_mul_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.IntegerIntervals.le_ceil_mul` of [lean/OAI/Analysis/PlanarPacking/Intervals.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Intervals.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.IntegerIntervals`):
--
--   ```lean
--   lemma le_ceil_mul_g (x : ℤ) {n : ℤ} (hn : 0 < n) : x ≤ -((-x)/n)*n
--   ```
--
--   **Used by.** The proofs of `OAI.SharpPlanar.IntegerIntervals.CBox.mul_check_g`, `OAI.SharpPlanar.IntegerIntervals.RBox.mul_check_g`, `OAI.SharpPlanar.IntegerIntervals.RBox.rat_check_g` and `OAI.SharpPlanar.IntegerIntervals.RBox.scale_check_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Intervals.lean (declaration OAI.SharpPlanar.IntegerIntervals.le_ceil_mul)

import Mathlib

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.IntegerIntervals

lemma le_ceil_mul_g (x : ℤ) {n : ℤ} (hn : 0 < n) : x ≤ -((-x)/n)*n := by
  sorry

end SharpPlanar.IntegerIntervals

end OAI
end
