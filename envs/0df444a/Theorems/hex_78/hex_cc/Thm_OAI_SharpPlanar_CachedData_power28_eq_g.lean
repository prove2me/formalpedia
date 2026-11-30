-- Prove2me | Theorems.hex_78.hex_cc.Thm_OAI_SharpPlanar_CachedData_power28_eq_g
-- name    : OAI.SharpPlanar.CachedData.power28_eq_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-08T22:11:08.192433+00:00
-- url     : https://prove2.me/theorems/78cc615b-b960-45e2-a4b5-453ba95f54c3
-- title:
--   OAI.SharpPlanar.CachedData.power28_eq_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.power28_eq` of [lean/OAI/Analysis/PlanarPacking/Certificate/Powers30.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Powers30.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact`):
--
--   ```lean
--   lemma power28_eq_g (j : Fin 6) (i k : Fin 16) : power28Expr j i k = power28 j i k
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerIntervals.CBox` (definitions bundle `OAIQ098G017` of this split); `OAI.SharpPlanar.CachedData.power28` and `OAI.SharpPlanar.CachedData.power28Expr` (definitions bundle `OAIQ098G248` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Bernstein28.N0_right.t0_contains_g`, `OAI.SharpPlanar.Bernstein28.N0_right.t1_contains_g`, `OAI.SharpPlanar.Bernstein28.N1_right.t1_contains_g`, `OAI.SharpPlanar.CachedData.hm28_0_0_5.realContains_g`, `OAI.SharpPlanar.CachedData.hm28_0_0_7.contains_g` and `OAI.SharpPlanar.CachedData.hm28_1_0_5.realContains_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Powers30.lean (declaration OAI.SharpPlanar.CachedData.power28_eq)

import Mathlib
import Definitions.hex_8a.hex_4c.Def_OAIQ098G248

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma power28_eq_g (j : Fin 6) (i k : Fin 16) : power28Expr j i k = power28 j i k := by
  sorry
end SharpPlanar.CachedData

end OAI
end
