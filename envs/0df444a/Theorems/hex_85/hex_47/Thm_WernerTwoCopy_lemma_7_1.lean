-- Prove2me | Theorems.hex_85.hex_47.Thm_WernerTwoCopy_lemma_7_1
-- name    : WernerTwoCopy.lemma_7_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:50.725229+00:00
-- url     : https://prove2.me/theorems/85476ce9-3249-5c1a-9427-0f49c0a89886
-- title:
--   Lemma 7.1 — balanced rank-$r$ decomposition $C=\sum_i x_iy_i^*$ with common Gram matrix and $y_i^*x_i=\mathrm{tr}(C)/r$
-- statement:
--   Let $C\in M_N(\mathbb C)$ satisfy $\mathrm{rank}(C)\le r\le N$. Then there exist vectors $x_1,\dots,x_r,y_1,\dots,y_r\in\mathbb C^N$ and a Hermitian positive semidefinite $G=(g_{ij})\in M_r(\mathbb C)$ such that
--
--   1. $C=\sum_{i=1}^rx_iy_i^*$;
--   2. $x_i^*x_j=y_i^*y_j=g_{ij}$ for every $i,j\in[r]$;
--   3. $y_i^*x_i=\mathrm{tr}(C)/r$ for every $i\in[r]$.
--
--   The left and right factors share one Gram matrix and every diagonal pairing is the same; this is the decomposition on which the proof of Theorem A runs.
--
--   Differences from the source:
--   - encoding: $r$ implicitly positive (indices $i\in[r]$, $\mathrm{tr}(C)/r$) → $r\in\mathbb N$, including $r=0$; reason: at $r=0$ the hypothesis forces $C=0$, the empty decomposition works and (43) has no index; the value $\mathrm{tr}(C)/r$ is undefined only there
--   - encoding: $N$ a positive integer (Section 5.1) → $N\in\mathbb N$, $N=0$ included (then $r=0$); reason: every vector and matrix space is zero, so the statement holds trivially there; the positive dimensions of Section 5.1 are a special case
-- source:
--   Fraser, Huber, Pozsgay, Vona, On the two-copy distillability of Werner states and a new partial trace inequality, arXiv:2607.24309v1, Lemma 7.1, Eqs. (41)–(43), p. 8

import Mathlib
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner

open Matrix
open scoped ComplexOrder

namespace WernerTwoCopy

/-- **Lemma 7.1** (balanced rank-`r` decomposition), arXiv:2607.24309v1, p. 8. If `C ∈ M_N(ℂ)` has
`rank(C) ≤ r ≤ N`, there are `x_1, …, x_r, y_1, …, y_r ∈ ℂ^N` and a Hermitian positive semidefinite
`G = (g_ij) ∈ M_r(ℂ)` with `C = Σ_i x_i y_i*` (41), `x_i* x_j = y_i* y_j = g_ij` for all `i, j` (42)
and `y_i* x_i = tr(C)/r` for every `i` (43). -/
theorem lemma_7_1 (N r : ℕ) (C : Matrix (Fin N) (Fin N) ℂ) (hC : C.rank ≤ r) (hrN : r ≤ N) :
    ∃ (x y : Fin r → Fin N → ℂ) (G : Matrix (Fin r) (Fin r) ℂ),
      G.PosSemidef ∧
      C = ∑ i, outer (x i) (y i) ∧
      (∀ i j, star (x i) ⬝ᵥ x j = G i j ∧ star (y i) ⬝ᵥ y j = G i j) ∧
      ∀ i, star (y i) ⬝ᵥ x i = C.trace / r := by sorry

end WernerTwoCopy
