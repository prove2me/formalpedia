-- Prove2me | Theorems.hex_cb.hex_ba.Thm_OAI_SharpPlanar_CachedData_trans93_eq_g
-- name    : OAI.SharpPlanar.CachedData.trans93_eq_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-09T03:00:40.920138+00:00
-- url     : https://prove2.me/theorems/cbba9490-b967-4fdc-9257-1d3933240626
-- title:
--   OAI.SharpPlanar.CachedData.trans93_eq_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.trans93_eq` of [lean/OAI/Analysis/PlanarPacking/Certificate/TransformedPowers100.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/TransformedPowers100.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact`):
--
--   ```lean
--   lemma trans93_eq_g (j : Fin 6) (i k : Fin 16) : trans93Expr j i k = trans93 j i k
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerIntervals.CBox` (definitions bundle `OAIQ098G017` of this split); `OAI.SharpPlanar.CachedData.trans93` (definitions bundle `OAIQ098G1452` of this split); `OAI.SharpPlanar.CachedData.trans93Expr` (definitions bundle `OAIQ098G1638` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.CachedData.tm0_93_1.KContains_g`, `OAI.SharpPlanar.CachedData.tm1_93_0.KContains_g`, `OAI.SharpPlanar.Residual93.bound0_1_g`, `OAI.SharpPlanar.Residual93.bound1_0_g` and `OAI.SharpPlanar.Residual93.bound1_1_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/TransformedPowers100.lean (declaration OAI.SharpPlanar.CachedData.trans93_eq)

import Mathlib
import Definitions.hex_cc.hex_b2.Def_OAIQ098G1452
import Definitions.hex_a0.hex_84.Def_OAIQ098G1638

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma trans93_eq_g (j : Fin 6) (i k : Fin 16) : trans93Expr j i k = trans93 j i k := by
  sorry
end SharpPlanar.CachedData

end OAI
end
