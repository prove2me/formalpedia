-- Prove2me | Theorems.hex_d8.hex_ca.Thm_SimplifiedQWR_theorem_3_10
-- name    : SimplifiedQWR.theorem_3_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:24.16146+00:00
-- url     : https://prove2.me/theorems/d8ca9fa6-d609-5652-ad6d-d9517077ab24
-- title:
--   Theorem 3.10: degree-$O_t(1)$ homotopy model of size $O_t(N_v^{t+1})$, geometrically local in $[0,N_v]^{t+1}$
-- statement:
--   For every $t$ there are constants $D$, $K$, $L$ depending only on $t$ such that every finite simplicial complex $X$ of dimension at most $t$ with $N_v$ vertices is homotopy equivalent to a simplicial complex $\mathcal X$ in which every vertex lies in at most $D$ simplices, with
--
--   $$|\mathcal X|\le K\,N_v^{t+1},$$
--
--   and $\mathcal X$ has a geometrically local embedding in $[0,N_v]^{t+1}\subset\mathbb R^{t+1}$ with constant $L$.
--
--   For dense complexes this removes the logarithmic factors of the general sparsification, and it is the geometric core of the layer-code construction.
--
--   Differences from the source:
--   - reading: "geometrically local embedding in ℝ^{t+1} within [0, N_v]^{t+1}" (not defined in the paper) → injective vertex placement in [0, N_v]^{t+1}, every edge of length ≤ L, at most L vertices in every unit ball, L = L(t); reason: standard Bravyi–Poulin–Terhal reading
--   - reading: "X^t a simplicial complex", "bounded degrees O_t(1)" → dimension at most t; every vertex in at most D(t) simplices; reason: standard meanings; subscripted constants depend on t only (p. 11)
-- source:
--   Hsieh, Li, Lin, Simplified Quantum Weight Reduction with Optimal Bounds, arXiv:2510.09601v2, Theorem 3.10, p. 23

import Mathlib
import Definitions.hex_a3.hex_67.Def_SimplifiedQWR_Complexes

open Matrix
open scoped Classical

namespace SimplifiedQWR

/-- Theorem 3.10 (arXiv:2510.09601v2, p. 23). For every `t` there are constants `D, K, L`
depending only on `t` such that every finite simplicial complex `X` of dimension at most `t` with
`N_v` vertices is homotopy equivalent to a simplicial complex `𝒳` of degree at most `D` with
`|𝒳| ⩽ K N_v^{t+1}` and a geometrically local embedding in `[0, N_v]^{t+1} ⊂ ℝ^{t+1}` with locality
constant `L`. -/
theorem theorem_3_10 :
    ∀ t : ℕ, ∃ (D : ℕ) (K L : ℝ), 0 < K ∧ 0 < L ∧
      ∀ X : SComplex, X.DimLE t →
        ∃ 𝒳 : SComplex,
          Nonempty (ContinuousMap.HomotopyEquiv X.Realization 𝒳.Realization) ∧
          (∀ v, 𝒳.vdeg v ≤ D) ∧
          (𝒳.size : ℝ) ≤ K * (Fintype.card X.V : ℝ) ^ (t + 1) ∧
          𝒳.GeomLocal t (Fintype.card X.V) L := by sorry

end SimplifiedQWR
