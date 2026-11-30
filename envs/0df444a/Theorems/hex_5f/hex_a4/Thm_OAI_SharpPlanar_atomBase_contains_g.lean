-- Prove2me | Theorems.hex_5f.hex_a4.Thm_OAI_SharpPlanar_atomBase_contains_g
-- name    : OAI.SharpPlanar.atomBase_contains_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-09T20:53:54.125251+00:00
-- url     : https://prove2.me/theorems/5fa42566-bd09-420d-936d-70b11150b01a
-- title:
--   OAI.SharpPlanar.atomBase_contains_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.atomBase_contains` of [lean/OAI/Analysis/PlanarPacking/AtomTail.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/AtomTail.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar`, with `open IntegerBasis`):
--
--   ```lean
--   lemma atomBase_contains_g (j : Fin 7) : Real.exp (-(314159/100000:ℝ)*dampingCap j) ≤ atomBase j
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.atomBase` (definitions bundle `OAIQ098G1643` of this split); `OAI.SharpPlanar.dampingCap` (definitions bundle `OAIQ098G362` of this split).
--
--   **Used by.** The proof of `OAI.SharpPlanar.decay_atomBase_g` of this split imports it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/AtomTail.lean (declaration OAI.SharpPlanar.atomBase_contains)

import Mathlib
import Definitions.hex_29.hex_1d.Def_OAIQ098G362
import Definitions.hex_a8.hex_06.Def_OAIQ098G1643

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar
open IntegerBasis
lemma atomBase_contains_g (j : Fin 7) : Real.exp (-(314159/100000:ℝ)*dampingCap j) ≤ atomBase j := by
  sorry
end SharpPlanar

end OAI
end
