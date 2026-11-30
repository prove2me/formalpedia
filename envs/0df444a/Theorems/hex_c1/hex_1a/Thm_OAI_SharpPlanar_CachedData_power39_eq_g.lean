-- Prove2me | Theorems.hex_c1.hex_1a.Thm_OAI_SharpPlanar_CachedData_power39_eq_g
-- name    : OAI.SharpPlanar.CachedData.power39_eq_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-09T06:16:00.561616+00:00
-- url     : https://prove2.me/theorems/c11a1d52-934d-4ea1-a07c-40b110616c51
-- title:
--   OAI.SharpPlanar.CachedData.power39_eq_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.power39_eq` of [lean/OAI/Analysis/PlanarPacking/Certificate/Powers40.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Powers40.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact`):
--
--   ```lean
--   lemma power39_eq_g (j : Fin 6) (i k : Fin 16) : power39Expr j i k = power39 j i k
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerIntervals.CBox` (definitions bundle `OAIQ098G017` of this split); `OAI.SharpPlanar.CachedData.power39` (definitions bundle `OAIQ098G256` of this split); `OAI.SharpPlanar.CachedData.power39Expr` (definitions bundle `OAIQ098G322` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Bernstein39.N1_left.t1_contains_g`, `OAI.SharpPlanar.Bernstein39.N1_right.t1_contains_g`, `OAI.SharpPlanar.CachedData.hm39_1_0_5.realContains_g` and `OAI.SharpPlanar.CachedData.power40_contains_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Powers40.lean (declaration OAI.SharpPlanar.CachedData.power39_eq)

import Mathlib
import Definitions.hex_17.hex_10.Def_OAIQ098G256
import Definitions.hex_a6.hex_08.Def_OAIQ098G322

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma power39_eq_g (j : Fin 6) (i k : Fin 16) : power39Expr j i k = power39 j i k := by
  sorry
end SharpPlanar.CachedData

end OAI
end
