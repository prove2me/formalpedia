-- Prove2me | Theorems.hex_c4.hex_94.Thm_OAI_SharpPlanar_CachedData_column64_0_r0_eq_g
-- name    : OAI.SharpPlanar.CachedData.column64_0_r0_eq_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-09T17:19:03.4162+00:00
-- url     : https://prove2.me/theorems/c49419f5-36f3-452c-a374-831b583be769
-- title:
--   OAI.SharpPlanar.CachedData.column64_0_r0_eq_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.column64_0_r0_eq` of [lean/OAI/Analysis/PlanarPacking/Certificate/Columns70.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Columns70.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact`):
--
--   ```lean
--   lemma column64_0_r0_eq_g (i k : Fin 16) : column64_0Expr 0 i k = column64_0_r0 i k
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerIntervals.CBox` (definitions bundle `OAIQ098G017` of this split); `OAI.SharpPlanar.CachedData.column64_0_r0` (definitions bundle `OAIQ098G194` of this split); `OAI.SharpPlanar.CachedData.column64_0Expr` (definitions bundle `OAIQ098G275` of this split).
--
--   **Used by.** The proof of `OAI.SharpPlanar.CachedData.tableTerm64_contains_g` of this split imports it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Columns70.lean (declaration OAI.SharpPlanar.CachedData.column64_0_r0_eq)

import Mathlib
import Definitions.hex_d8.hex_75.Def_OAIQ098G194
import Definitions.hex_66.hex_23.Def_OAIQ098G275

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma column64_0_r0_eq_g (i k : Fin 16) : column64_0Expr 0 i k = column64_0_r0 i k := by
  sorry
end SharpPlanar.CachedData

end OAI
end
