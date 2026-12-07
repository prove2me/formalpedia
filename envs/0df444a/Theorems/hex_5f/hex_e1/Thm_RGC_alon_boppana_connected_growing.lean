-- Prove2me | Theorems.hex_5f.hex_e1.Thm_RGC_alon_boppana_connected_growing
-- name    : RGC.alon_boppana_connected_growing
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-07T17:41:21.106714+00:00
-- url     : https://prove2.me/theorems/5fe1c809-5686-5366-b866-3eeddb0323f7
-- title:
--   The Alon–Boppana theorem for connected regular graphs on growing vertex sets
-- statement:
--   **Alon--Boppana theorem (asymptotic form).** Let $d$ be a natural number and let $G_n$ be a sequence of finite connected $d$-regular graphs, where $G_n$ has $N(n)$ vertices and $N(n)\to\infty$. Then
--
--   $$2\sqrt{d-1} \;\le\; \liminf_{n \to \infty}\ \lambda_n,$$
--
--   where $\lambda_n$ is the supremum of $|z|$ over the eigenvalues $z$ of the adjacency matrix of $G_n$ with $|z| \neq d$ (and $0$ if there is none).
--
--   No $d$-regular family can beat $2\sqrt{d-1}$, so Ramanujan graphs are optimal expanders. Compared with the earlier milestone `RGC.alon_boppana`, the graphs live on $N(n)$ vertices instead of exactly $n$ vertices, since no $d$-regular graph on $n$ vertices exists for every $n$ when $d\ge1$, and connectivity is assumed, since the eigenvalue $d$ of a disconnected graph is excluded from $\lambda_n$ with its full multiplicity.
-- source:
--   N. Alon, "Eigenvalues and expanders", Combinatorica 6 (1986), 83-96, https://doi.org/10.1007/BF02579166; A. Nilli, "On the second eigenvalue of graphs", Discrete Mathematics 91 (1991), 207-210, https://doi.org/10.1016/0012-365X(91)90212-8.

import Definitions.hex_46.hex_22.Def_RGC_Graphs
open scoped Classical

namespace RGC

/-- **Alon--Boppana theorem (asymptotic form).** For any sequence of finite connected
`d`-regular graphs whose numbers of vertices tend to infinity, the liminf of the
non-trivial spectral radius is at least `2 * sqrt(d - 1)`. Hence the Ramanujan bound is
optimal: no spectral gap beyond `2 * sqrt(d - 1)` is possible for `d`-regular expanders. -/
theorem alon_boppana_connected_growing (d : ℕ) (N : ℕ → ℕ)
    (hN : Filter.Tendsto N Filter.atTop Filter.atTop)
    (G : (n : ℕ) → SimpleGraph (Fin (N n)))
    (hreg : ∀ n, (G n).IsRegularOfDegree d)
    (hconn : ∀ n, (G n).Connected) :
    ramanujanBound d ≤
      Filter.liminf (fun n => nontrivialSpectralRadius d (G n)) Filter.atTop := by
  sorry

end RGC
