-- Prove2me | Theorems.hex_ab.hex_91.Thm_OAI_SharpPlanar_CachedData_mpower1_9_contains_g
-- name    : OAI.SharpPlanar.CachedData.mpower1_9_contains_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-07T21:19:56.329725+00:00
-- url     : https://prove2.me/theorems/ab918844-dac4-4828-8beb-868f3afa71c3
-- title:
--   OAI.SharpPlanar.CachedData.mpower1_9_contains_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.mpower1_9_contains` of [lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers10.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers10.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid`):
--
--   ```lean
--   lemma mpower1_9_contains_g (j : Fin 6) (i k : Fin 16) :
--       (mpower1_9 j i k).Contains (momentPower 9 (z (quadraturePoint j.val (16*i.val+k.val))))
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.z` (definitions bundle `OAIQ098G001` of this split); `OAI.SharpPlanar.IntegerGrid.quadraturePoint` (definitions bundle `OAIQ098G072` of this split); `OAI.SharpPlanar.IntegerIntervals.CBox.Contains` (definitions bundle `OAIQ098G083` of this split); `OAI.SharpPlanar.momentPower` (definitions bundle `OAIQ098G1643` of this split); `OAI.SharpPlanar.CachedData.mpower1_9` (definitions bundle `OAIQ098G474` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Bernstein16.N0_left.t7_contains_g`, `OAI.SharpPlanar.Bernstein16.N0_right.t7_contains_g`, `OAI.SharpPlanar.Bernstein16.N1_left.t7_contains_g`, `OAI.SharpPlanar.Bernstein16.N1_right.t7_contains_g`, `OAI.SharpPlanar.Bernstein19.N0_left.bound_g`, `OAI.SharpPlanar.Bernstein19.N0_right.bound_g`, `OAI.SharpPlanar.Bernstein19.N1_left.bound_g`, `OAI.SharpPlanar.Bernstein19.N1_right.bound_g`, `OAI.SharpPlanar.Bernstein21.N0_left.bound_g`, `OAI.SharpPlanar.Bernstein21.N0_right.bound_g`, `OAI.SharpPlanar.Bernstein21.N1_left.bound_g`, `OAI.SharpPlanar.Bernstein21.N1_right.bound_g`, `OAI.SharpPlanar.Bernstein24.N0_left.t7_contains_g`, `OAI.SharpPlanar.Bernstein24.N0_right.t7_contains_g`, `OAI.SharpPlanar.Bernstein24.N1_left.t7_contains_g`, `OAI.SharpPlanar.Bernstein24.N1_right.t7_contains_g`, `OAI.SharpPlanar.Bernstein25.N0_left.t7_contains_g`, `OAI.SharpPlanar.Bernstein25.N0_right.t7_contains_g`, `OAI.SharpPlanar.Bernstein25.N1_left.t7_contains_g`, `OAI.SharpPlanar.Bernstein25.N1_right.t7_contains_g`, `OAI.SharpPlanar.Bernstein27.N0_left.t7_contains_g`, `OAI.SharpPlanar.Bernstein27.N0_right.t7_contains_g`, `OAI.SharpPlanar.Bernstein27.N1_left.t7_contains_g`, `OAI.SharpPlanar.Bernstein27.N1_right.t7_contains_g`, `OAI.SharpPlanar.Bernstein28.N0_left.t7_contains_g`, `OAI.SharpPlanar.Bernstein28.N0_right.t7_contains_g`, `OAI.SharpPlanar.Bernstein28.N1_left.t7_contains_g`, `OAI.SharpPlanar.Bernstein28.N1_right.t7_contains_g`, `OAI.SharpPlanar.Bernstein3.N0_left.bound_g`, `OAI.SharpPlanar.Bernstein3.N0_right.bound_g`, `OAI.SharpPlanar.Bernstein3.N1_left.bound_g`, `OAI.SharpPlanar.Bernstein3.N1_right.bound_g`, `OAI.SharpPlanar.Bernstein4.N0_left.bound_g`, `OAI.SharpPlanar.Bernstein4.N0_right.bound_g`, `OAI.SharpPlanar.Bernstein4.N1_left.bound_g`, `OAI.SharpPlanar.Bernstein4.N1_right.bound_g`, `OAI.SharpPlanar.Bernstein7.N0_left.t7_contains_g`, `OAI.SharpPlanar.Bernstein7.N0_right.t7_contains_g`, `OAI.SharpPlanar.Bernstein7.N1_left.t7_contains_g`, `OAI.SharpPlanar.Bernstein7.N1_right.t7_contains_g`, `OAI.SharpPlanar.CachedData.hk0_1_9_contains_g`, `OAI.SharpPlanar.CachedData.hk15_1_9_contains_g`, `OAI.SharpPlanar.CachedData.hk1_1_9_contains_g`, `OAI.SharpPlanar.CachedData.hm12_0_1_9.realContains_g`, `OAI.SharpPlanar.CachedData.hm12_1_1_9.realContains_g`, `OAI.SharpPlanar.CachedData.hm13_0_1_9.realContains_g`, `OAI.SharpPlanar.CachedData.hm13_1_1_9.realContains_g`, `OAI.SharpPlanar.CachedData.hm9_0_1_9.realContains_g`, `OAI.SharpPlanar.CachedData.hm9_1_1_9.realContains_g` and `OAI.SharpPlanar.CachedData.mpower1_10_contains_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers10.lean (declaration OAI.SharpPlanar.CachedData.mpower1_9_contains)

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Definitions.hex_52.hex_1d.Def_OAIQ098G474
import Definitions.hex_a8.hex_06.Def_OAIQ098G1643

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
lemma mpower1_9_contains_g (j : Fin 6) (i k : Fin 16) :
    (mpower1_9 j i k).Contains (momentPower 9 (z (quadraturePoint j.val (16*i.val+k.val)))) := by
  sorry
end SharpPlanar.CachedData

end OAI
end
