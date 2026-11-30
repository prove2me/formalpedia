-- Prove2me | Theorems.hex_b1.hex_80.Thm_OAI_AtomicTriangular_Construction_actualSchwartz_radial_x
-- name    : OAI.AtomicTriangular.Construction.actualSchwartz_radial_x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T03:51:24.385512+00:00
-- url     : https://prove2.me/theorems/b1806a25-9133-4d6e-b21a-46bd760eead0
-- title:
--   OAI.AtomicTriangular.Construction.actualSchwartz_radial_x: intermediate lemma from OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.AtomicTriangular.sharp_gaussian_minorants_atomic`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.AtomicTriangular.Construction.actualSchwartz_radial` of [lean/OAI/Analysis/Triangular/Construction/Normalization.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Construction/Normalization.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.AtomicTriangular.Construction`, with `open scoped BigOperators FourierTransform SchwartzMap`, `open Complex`):
--
--   ```lean
--   lemma actualSchwartz_radial_x (side : Fin 2) {z : ℝ} (hz : 0<z) (hzB : z ≤ Z) :
--       Radial (actualSchwartz side z hz hzB)
--   ```
--
--   **Definitions.** The statement is written with `OAI.AtomicTriangular.Construction.actualSchwartz` (definitions bundle `OAIQ257X006` of this split); `OAI.AtomicTriangular.Radial`, `OAI.AtomicTriangular.Construction.Plane` and `OAI.AtomicTriangular.Construction.Z` (the published bundle `Def_AtomicGaussian`).
--
--   **Used by.** The definitions bundles `OAIQ257X029` and `OAIQ257X034` of this split import it.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Construction/Normalization.lean (declaration OAI.AtomicTriangular.Construction.actualSchwartz_radial)

import Mathlib
import Definitions.hex_ad.hex_0d.Def_AtomicGaussian
import Definitions.hex_4f.hex_eb.Def_OAIQ257X006

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators FourierTransform SchwartzMap
open Complex
namespace AtomicTriangular.Construction
lemma actualSchwartz_radial_x (side : Fin 2) {z : ℝ} (hz : 0<z) (hzB : z ≤ Z) :
    Radial (actualSchwartz side z hz hzB) := by
  sorry
end AtomicTriangular.Construction
end

end OAI
end
