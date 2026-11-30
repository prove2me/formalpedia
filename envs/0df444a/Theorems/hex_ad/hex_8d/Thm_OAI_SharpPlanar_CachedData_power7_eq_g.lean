-- Prove2me | Theorems.hex_ad.hex_8d.Thm_OAI_SharpPlanar_CachedData_power7_eq_g
-- name    : OAI.SharpPlanar.CachedData.power7_eq_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-09T02:20:19.906997+00:00
-- url     : https://prove2.me/theorems/ad8df69e-6ae8-4793-b4f4-331d02909876
-- title:
--   OAI.SharpPlanar.CachedData.power7_eq_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.power7_eq` of [lean/OAI/Analysis/PlanarPacking/Certificate/Powers10.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Powers10.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact`):
--
--   ```lean
--   lemma power7_eq_g (j : Fin 6) (i k : Fin 16) : power7Expr j i k = power7 j i k
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerIntervals.CBox` (definitions bundle `OAIQ098G017` of this split); `OAI.SharpPlanar.CachedData.power7` (definitions bundle `OAIQ098G287` of this split); `OAI.SharpPlanar.CachedData.power7Expr` (definitions bundle `OAIQ098G344` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Bernstein7.N0_left.t0_contains_g`, `OAI.SharpPlanar.Bernstein7.N0_left.t11_contains_g`, `OAI.SharpPlanar.Bernstein7.N0_left.t12_contains_g`, `OAI.SharpPlanar.Bernstein7.N0_left.t1_contains_g`, `OAI.SharpPlanar.Bernstein7.N0_left.t6_contains_g`, `OAI.SharpPlanar.Bernstein7.N0_right.t0_contains_g`, `OAI.SharpPlanar.Bernstein7.N0_right.t11_contains_g`, `OAI.SharpPlanar.Bernstein7.N0_right.t12_contains_g`, `OAI.SharpPlanar.Bernstein7.N0_right.t1_contains_g`, `OAI.SharpPlanar.Bernstein7.N1_left.t0_contains_g`, `OAI.SharpPlanar.Bernstein7.N1_left.t11_contains_g`, `OAI.SharpPlanar.Bernstein7.N1_left.t12_contains_g`, `OAI.SharpPlanar.Bernstein7.N1_left.t1_contains_g`, `OAI.SharpPlanar.Bernstein7.N1_left.t3_contains_g`, `OAI.SharpPlanar.Bernstein7.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein7.N1_right.t0_contains_g`, `OAI.SharpPlanar.Bernstein7.N1_right.t11_contains_g`, `OAI.SharpPlanar.Bernstein7.N1_right.t12_contains_g`, `OAI.SharpPlanar.Bernstein7.N1_right.t1_contains_g`, `OAI.SharpPlanar.CachedData.hm7_0_0_10.realContains_g`, `OAI.SharpPlanar.CachedData.hm7_0_0_11.realContains_g`, `OAI.SharpPlanar.CachedData.hm7_0_0_15.realContains_g`, `OAI.SharpPlanar.CachedData.hm7_0_0_5.realContains_g`, `OAI.SharpPlanar.CachedData.hm7_0_0_7.contains_g`, `OAI.SharpPlanar.CachedData.hm7_0_0_8.contains_g`, `OAI.SharpPlanar.CachedData.hm7_0_0_9.realContains_g`, `OAI.SharpPlanar.CachedData.hm7_1_0_10.realContains_g`, `OAI.SharpPlanar.CachedData.hm7_1_0_11.realContains_g`, `OAI.SharpPlanar.CachedData.hm7_1_0_15.realContains_g`, `OAI.SharpPlanar.CachedData.hm7_1_0_4.realContains_g`, `OAI.SharpPlanar.CachedData.hm7_1_0_5.realContains_g`, `OAI.SharpPlanar.CachedData.hm7_1_0_6.realContains_g`, `OAI.SharpPlanar.CachedData.hm7_1_0_7.realContains_g`, `OAI.SharpPlanar.CachedData.hm7_1_0_8.contains_g` and `OAI.SharpPlanar.CachedData.hm7_1_0_9.realContains_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Powers10.lean (declaration OAI.SharpPlanar.CachedData.power7_eq)

import Mathlib
import Definitions.hex_26.hex_a3.Def_OAIQ098G287
import Definitions.hex_14.hex_b2.Def_OAIQ098G344

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma power7_eq_g (j : Fin 6) (i k : Fin 16) : power7Expr j i k = power7 j i k := by
  sorry
end SharpPlanar.CachedData

end OAI
end
