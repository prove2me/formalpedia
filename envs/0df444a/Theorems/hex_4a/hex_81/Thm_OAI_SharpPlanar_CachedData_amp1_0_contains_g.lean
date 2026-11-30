-- Prove2me | Theorems.hex_4a.hex_81.Thm_OAI_SharpPlanar_CachedData_amp1_0_contains_g
-- name    : OAI.SharpPlanar.CachedData.amp1_0_contains_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-07T19:52:18.875835+00:00
-- url     : https://prove2.me/theorems/4a818af3-b5b8-4d62-a929-e70dbd48e671
-- title:
--   OAI.SharpPlanar.CachedData.amp1_0_contains_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.amp1_0_contains` of [lean/OAI/Analysis/PlanarPacking/Certificate/Amplitudes.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Amplitudes.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact`):
--
--   ```lean
--   lemma amp1_0_contains_g (j : Fin 6) (i k : Fin 16) :
--       (amp1_0 j i k).Contains ((fejerWeight (16*i.val+k.val):ℂ)*waveAmplitude false 1 j.val (quadraturePoint j.val (16*i.val+k.val)))
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.CachedData.amp1_0` (definitions bundle `OAIQ098G017` of this split); `OAI.SharpPlanar.fejerWeight`, `OAI.SharpPlanar.IntegerBasis.waveAmplitude` and `OAI.SharpPlanar.IntegerGrid.quadraturePoint` (definitions bundle `OAIQ098G072` of this split); `OAI.SharpPlanar.IntegerIntervals.CBox.Contains` (definitions bundle `OAIQ098G083` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.CachedData.column13_0_contains_g`, `OAI.SharpPlanar.CachedData.column1_0_contains_g`, `OAI.SharpPlanar.CachedData.tableTerm25_contains_g`, `OAI.SharpPlanar.CachedData.tableTerm37_contains_g`, `OAI.SharpPlanar.CachedData.tableTerm49_contains_g`, `OAI.SharpPlanar.CachedData.tableTerm61_contains_g`, `OAI.SharpPlanar.CachedData.tableTerm73_contains_g`, `OAI.SharpPlanar.CachedData.tableTerm85_contains_g`, `OAI.SharpPlanar.CachedData.tableTerm97_contains_g`, `OAI.SharpPlanar.Numerical.U25.entry0_0_contains_g`, `OAI.SharpPlanar.Numerical.U25.entry3_0_contains_g`, `OAI.SharpPlanar.Numerical.U25.wuminus_column_g`, `OAI.SharpPlanar.Numerical.U25.wuplus_column_g`, `OAI.SharpPlanar.Numerical.U37.entry0_0_contains_g`, `OAI.SharpPlanar.Numerical.U37.entry3_0_contains_g`, `OAI.SharpPlanar.Numerical.U37.wuminus_column_g`, `OAI.SharpPlanar.Numerical.U37.wuplus_column_g`, `OAI.SharpPlanar.Numerical.U49.entry0_0_contains_g`, `OAI.SharpPlanar.Numerical.U49.entry3_0_contains_g`, `OAI.SharpPlanar.Numerical.U49.wuminus_column_g`, `OAI.SharpPlanar.Numerical.U49.wuplus_column_g`, `OAI.SharpPlanar.Numerical.U61.entry0_0_contains_g`, `OAI.SharpPlanar.Numerical.U61.entry3_0_contains_g`, `OAI.SharpPlanar.Numerical.U61.wuminus_column_g`, `OAI.SharpPlanar.Numerical.U61.wuplus_column_g`, `OAI.SharpPlanar.Numerical.U73.entry0_0_contains_g`, `OAI.SharpPlanar.Numerical.U73.entry3_0_contains_g`, `OAI.SharpPlanar.Numerical.U73.wuminus_column_g`, `OAI.SharpPlanar.Numerical.U73.wuplus_column_g`, `OAI.SharpPlanar.Numerical.U85.entry0_0_contains_g`, `OAI.SharpPlanar.Numerical.U85.entry3_0_contains_g`, `OAI.SharpPlanar.Numerical.U85.wuminus_column_g`, `OAI.SharpPlanar.Numerical.U85.wuplus_column_g`, `OAI.SharpPlanar.Numerical.U97.entry0_0_contains_g`, `OAI.SharpPlanar.Numerical.U97.entry3_0_contains_g`, `OAI.SharpPlanar.Numerical.U97.wuminus_column_g` and `OAI.SharpPlanar.Numerical.U97.wuplus_column_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Amplitudes.lean (declaration OAI.SharpPlanar.CachedData.amp1_0_contains)

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_15.hex_ea.Def_OAIQ098G083

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma amp1_0_contains_g (j : Fin 6) (i k : Fin 16) :
    (amp1_0 j i k).Contains ((fejerWeight (16*i.val+k.val):ℂ)*waveAmplitude false 1 j.val (quadraturePoint j.val (16*i.val+k.val))) := by
  sorry
end SharpPlanar.CachedData

end OAI
end
