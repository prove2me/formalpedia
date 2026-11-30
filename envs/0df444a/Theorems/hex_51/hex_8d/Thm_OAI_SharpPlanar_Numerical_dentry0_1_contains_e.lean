-- Prove2me | Theorems.hex_51.hex_8d.Thm_OAI_SharpPlanar_Numerical_dentry0_1_contains_e
-- name    : OAI.SharpPlanar.Numerical.dentry0_1_contains_e
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-05T21:58:48.083583+00:00
-- url     : https://prove2.me/theorems/518dde27-ce0d-43d0-a592-476c22d5db15
-- title:
--   OAI.SharpPlanar.Numerical.dentry0_1_contains_e: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.Numerical.dentry0_1_contains` of [lean/OAI/Analysis/PlanarPacking/Certificate/DEntries.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/DEntries.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.Numerical`, with `open IntegerIntervals IntegerBasis IntegerGrid CachedData`):
--
--   ```lean
--   lemma dentry0_1_contains_e : dentry0_1.Contains (S (columnVector node3 false) (node1,false))
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.Node`, `OAI.SharpPlanar.Numerical.node1` and `OAI.SharpPlanar.Numerical.node3` (definitions bundle `OAIQ098E000` of this split); `OAI.SharpPlanar.X` (definitions bundle `OAIQ098E001` of this split); `OAI.SharpPlanar.S` and `OAI.SharpPlanar.columnVector` (definitions bundle `OAIQ098E004` of this split); `OAI.SharpPlanar.IntegerIntervals.RBox.Contains` (definitions bundle `OAIQ098E028` of this split); `OAI.SharpPlanar.Numerical.dentry0_1` (definitions bundle `OAIQ098E030` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Numerical.defectminus_norm_e` and `OAI.SharpPlanar.Numerical.defectplus_norm_e` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/DEntries.lean (declaration OAI.SharpPlanar.Numerical.dentry0_1_contains)

import Mathlib
import Definitions.hex_11.hex_de.Def_OAIQ098E004
import Definitions.hex_e5.hex_a5.Def_OAIQ098E028
import Definitions.hex_bc.hex_ad.Def_OAIQ098E030

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.Numerical
open IntegerIntervals IntegerBasis IntegerGrid CachedData
lemma dentry0_1_contains_e : dentry0_1.Contains (S (columnVector node3 false) (node1,false)) := by
  sorry
end SharpPlanar.Numerical

end OAI
end
