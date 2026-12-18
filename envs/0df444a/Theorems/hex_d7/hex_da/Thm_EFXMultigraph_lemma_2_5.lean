-- Prove2me | Theorems.hex_d7.hex_da.Thm_EFXMultigraph_lemma_2_5
-- name    : EFXMultigraph.lemma_2_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:56:39.397668+00:00
-- url     : https://prove2.me/theorems/d7daaebe-1bf2-591c-8aac-7b284948b6ee
-- title:
--   Lemma 2.5 — in a unitary orientation X_j ⪰_j b_{i,j} and X_j ⪰_j b_{j,i}
-- statement:
--   Lemma 2.5 (arXiv:2606.18665v1, p. 8). If $X$ is a unitary orientation, then for any agents $i,j$: $X_j\succeq_jb_{i,j}$ and $X_j\succeq_jb_{j,i}$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2606.18665v1, Lemma 2.5, p. 8 (PDF 8)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma 2.5 (arXiv:2606.18665v1, p. 8). If `X` is a unitary orientation, then for any agents
`i` and `j`, `X_j ⪰_j b_{i,j}` and `X_j ⪰_j b_{j,i}`. -/
theorem lemma_2_5 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : IsOrientation I.graph X ∧ IsUnitary U X) (i j : Fin n) :
    I.v j (U.b i j) ≤ I.v j (X j) ∧ I.v j (U.b j i) ≤ I.v j (X j) := by sorry

end EFXMultigraph
