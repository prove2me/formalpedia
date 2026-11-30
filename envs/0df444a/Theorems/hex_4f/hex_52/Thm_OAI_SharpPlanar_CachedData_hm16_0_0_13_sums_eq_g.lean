-- Prove2me | Theorems.hex_4f.hex_52.Thm_OAI_SharpPlanar_CachedData_hm16_0_0_13_sums_eq_g
-- name    : OAI.SharpPlanar.CachedData.hm16_0_0_13.sums_eq_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-08T22:44:54.05358+00:00
-- url     : https://prove2.me/theorems/4f529c1b-aecb-4b35-b23f-2c97e9a8ea78
-- title:
--   OAI.SharpPlanar.CachedData.hm16_0_0_13.sums_eq_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.hm16_0_0_13.sums_eq` of [lean/OAI/Analysis/PlanarPacking/Certificate/LowBlock16_1.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/LowBlock16_1.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData.hm16_0_0_13`, with `open IntegerIntervals IntegerBasis IntegerGrid`):
--
--   ```lean
--   lemma sums_eq_g (j : Fin 6) (i : Fin 16) : chunk j i = sums j i
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerIntervals.CBox` (definitions bundle `OAIQ098G017` of this split); `OAI.SharpPlanar.CachedData.hm16_0_0_13.sums` (definitions bundle `OAIQ098G862` of this split); `OAI.SharpPlanar.CachedData.hm16_0_0_13.chunk` (definitions bundle `OAIQ098G872` of this split).
--
--   **Used by.** The proof of `OAI.SharpPlanar.CachedData.hm16_0_0_13.realContains_g` of this split imports it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/LowBlock16_1.lean (declaration OAI.SharpPlanar.CachedData.hm16_0_0_13.sums_eq)

import Mathlib
import Definitions.hex_bd.hex_28.Def_OAIQ098G862
import Definitions.hex_4b.hex_99.Def_OAIQ098G872

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
namespace hm16_0_0_13
lemma sums_eq_g (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  sorry
end hm16_0_0_13
end SharpPlanar.CachedData

end OAI
end
