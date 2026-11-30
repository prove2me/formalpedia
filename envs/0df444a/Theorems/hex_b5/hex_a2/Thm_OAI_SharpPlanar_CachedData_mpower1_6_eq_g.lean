-- Prove2me | Theorems.hex_b5.hex_a2.Thm_OAI_SharpPlanar_CachedData_mpower1_6_eq_g
-- name    : OAI.SharpPlanar.CachedData.mpower1_6_eq_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-08T22:10:08.982207+00:00
-- url     : https://prove2.me/theorems/b5a2801f-9ad9-495b-8aab-5288c1261d31
-- title:
--   OAI.SharpPlanar.CachedData.mpower1_6_eq_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.mpower1_6_eq` of [lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers10.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers10.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid`):
--
--   ```lean
--   lemma mpower1_6_eq_g (j : Fin 6) (i k : Fin 16) : mpower1_6Expr j i k = mpower1_6 j i k
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerIntervals.CBox` (definitions bundle `OAIQ098G017` of this split); `OAI.SharpPlanar.CachedData.mpower1_6Expr` (definitions bundle `OAIQ098G1490` of this split); `OAI.SharpPlanar.CachedData.mpower1_6` (definitions bundle `OAIQ098G470` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Bernstein24.N1_left.t4_contains_g`, `OAI.SharpPlanar.Bernstein24.N1_right.t4_contains_g`, `OAI.SharpPlanar.Bernstein25.N0_left.t4_contains_g`, `OAI.SharpPlanar.Bernstein25.N0_right.t4_contains_g`, `OAI.SharpPlanar.Bernstein25.N1_left.t4_contains_g`, `OAI.SharpPlanar.Bernstein25.N1_right.t4_contains_g`, `OAI.SharpPlanar.Bernstein33.N0_left.t4_contains_g`, `OAI.SharpPlanar.Bernstein33.N0_right.t4_contains_g`, `OAI.SharpPlanar.Bernstein33.N1_left.t4_contains_g`, `OAI.SharpPlanar.Bernstein33.N1_right.t4_contains_g`, `OAI.SharpPlanar.Bernstein4.N0_left.t4_contains_g`, `OAI.SharpPlanar.Bernstein4.N0_right.t4_contains_g`, `OAI.SharpPlanar.Bernstein4.N1_left.t4_contains_g`, `OAI.SharpPlanar.Bernstein4.N1_right.t4_contains_g`, `OAI.SharpPlanar.Bernstein7.N0_left.t4_contains_g`, `OAI.SharpPlanar.Bernstein7.N0_right.t4_contains_g`, `OAI.SharpPlanar.Bernstein7.N1_left.t4_contains_g` and `OAI.SharpPlanar.CachedData.hm24_1_1_6.contains_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers10.lean (declaration OAI.SharpPlanar.CachedData.mpower1_6_eq)

import Mathlib
import Definitions.hex_49.hex_20.Def_OAIQ098G1490

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
lemma mpower1_6_eq_g (j : Fin 6) (i k : Fin 16) : mpower1_6Expr j i k = mpower1_6 j i k := by
  sorry
end SharpPlanar.CachedData

end OAI
end
