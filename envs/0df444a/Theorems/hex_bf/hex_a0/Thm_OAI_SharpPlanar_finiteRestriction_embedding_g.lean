-- Prove2me | Theorems.hex_bf.hex_a0.Thm_OAI_SharpPlanar_finiteRestriction_embedding_g
-- name    : OAI.SharpPlanar.finiteRestriction_embedding_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-09T03:40:55.26719+00:00
-- url     : https://prove2.me/theorems/bfa04b51-a99a-42c0-9538-b2045e2372ca
-- title:
--   OAI.SharpPlanar.finiteRestriction_embedding_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.finiteRestriction_embedding` of [lean/OAI/Analysis/PlanarPacking/FiniteCoordinates.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/FiniteCoordinates.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar`, with `open scoped BigOperators ENNReal`):
--
--   ```lean
--   lemma finiteRestriction_embedding_g (x : L1Finite ι) :
--       finiteRestriction e he (finiteEmbedding e x) = x
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.Node` (definitions bundle `OAIQ098G000` of this split); `OAI.SharpPlanar.X` (definitions bundle `OAIQ098G001` of this split); `OAI.SharpPlanar.L1Finite` (definitions bundle `OAIQ098G004` of this split); `OAI.SharpPlanar.finiteEmbedding` and `OAI.SharpPlanar.finiteRestriction` (definitions bundle `OAIQ098G010` of this split).
--
--   **Used by.** The proof of `OAI.SharpPlanar.finiteEmbedding_norm_g` of this split imports it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/FiniteCoordinates.lean (declaration OAI.SharpPlanar.finiteRestriction_embedding)

import Mathlib
import Definitions.hex_de.hex_2c.Def_OAIQ098G010

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

open scoped BigOperators ENNReal
namespace SharpPlanar
section
variable {ι : Type*} [Fintype ι]
  (e : ι → Node × Bool) (he : Function.Injective e)
lemma finiteRestriction_embedding_g (x : L1Finite ι) :
    finiteRestriction e he (finiteEmbedding e x) = x := by
  sorry
end
end SharpPlanar

end OAI
end
