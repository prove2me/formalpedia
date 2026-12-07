-- Prove2me | Theorems.hex_94.hex_76.Thm_QFTLocalOps_lemma_59
-- name    : QFTLocalOps.lemma_59
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:50.551247+00:00
-- url     : https://prove2.me/theorems/9476345f-f3e7-5072-b7e6-9680a5669879
-- title:
--   Lemma 59 — a criterion for (G3)
-- statement:
--   Let $\hat E$ be a real-valued entire function on Minkowski spacetime and $v\neq0$ such that for every $z$, $s\mapsto\hat E(z+sv)$ is not a finite sum of products of exponentials and polynomials. Then (G3) holds for $\tilde E(x,y)=\hat E(x-y)$: for every nonempty open $Y$, $\operatorname{span}\{\tilde E(\bullet,y):y\in Y\}$ is infinite-dimensional.
--
--   Differences from the source:
--   - encoding: Minkowski spacetime M; exponentials and polynomials → a finite-dimensional real inner product space E (the metric plays no role); complex exponentials and polynomials; reason: the statement only uses the vector-space structure
--   - reading: for any open Y → for any nonempty open Y; reason: for Y = ∅ the span is {0}
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, p. 52, Lemma 59

import Mathlib
import Definitions.hex_aa.hex_ae.Def_WallGSL_Spacetime
import Definitions.hex_c5.hex_e8.Def_QFTLocalOps_Weyl
import Definitions.hex_59.hex_d1.Def_QFTLocalOps_Spacetime
import Definitions.hex_92.hex_c1.Def_QFTLocalOps_FreeField
import Definitions.hex_0e.hex_5f.Def_QFTLocalOps_Generic

open scoped Manifold Topology ContDiff
open Set Filter MeasureTheory

namespace QFTLocalOps

/-- arXiv:2607.12976v2, Lemma 59, p. 52. Let `Ê` be a real-valued entire function on Minkowski
spacetime (here the finite-dimensional real vector space `E`) and `v ≠ 0` such that for every
`z`, `s ↦ Ê(z + s v)` is not a finite sum of products of exponentials and polynomials in `s`.
Then condition (G3) holds for `Ẽ(x, y) = Ê(x - y)`. -/
theorem lemma_59 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (Ehat : E → ℝ) (hent : IsEntire Ehat) (v : E) (hv : v ≠ 0)
    (hnot : ∀ z : E, ¬ IsExpPoly (fun s : ℝ => Ehat (z + s • v))) :
    HasG3 (fun x y : E => Ehat (x - y)) := by sorry

end QFTLocalOps
