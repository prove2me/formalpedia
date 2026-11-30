-- Prove2me | Theorems.hex_c8.hex_8a.Thm_MetricTSPSublinear_cell_decomposition_exists
-- name    : MetricTSPSublinear.cell_decomposition_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:11:47.601596+00:00
-- url     : https://prove2.me/theorems/c88a7b40-c6a6-5c07-bbfa-1f1b242c03fc
-- title:
--   Section 6: the random cell decomposition satisfies the port-density guarantees
-- statement:
--   The **random cell decomposition** of Section 6 of Azarmehr–Behnezhad and its guarantees, stated in the discrete model of `MTSPR_MATH3`.
--
--   **The construction** (paper, Section 6).
--
--   1. Call a core node *essential* if its degree is not two. Take a random radius $R\in[\ell,2\ell]$; the components of the union of the balls of radius $R$ around the essential nodes are the *buffer cells*.
--   2. The rest of the core consists of edge-disjoint paths. Each path is cut into *interval cells* of length $\ell$ at the points $\theta+j\ell$, with an independent random shift $\theta\in[0,\ell]$ per path.
--   3. The *ports* are the cut points.
--
--   In the formalization the core is first subdivided so that every cut point is a node (mesh $\le\mu'$). The radius and the shifts are drawn from $G$ equally spaced values, which costs an additive $\delta=6|S|/G$ in the densities.
--
--   **Claim.** Let $C$ be a core with at least two nodes, and let $\ell>0$, $G\ge1$ and $\mu'>0$. Then there is a subdivision $C'$ of $C$ that keeps the terminals $S$, the net $N$, $r$, $\theta$ and the point map $q$ (composed with the embedding), and has mesh at most $\mu'$. Moreover, there is a random cell decomposition $\Delta_\omega$ of $C'$, with $\omega$ uniform on a finite set, such that:
--
--   1. *Ports on a path:* every fixed core path of length $L$ contains in expectation at most $3L/\ell+\delta$ ports;
--   2. *Ports near a node:* for $0\le\rho<\ell/2$, every fixed node has in expectation at most $6\rho/\ell+\delta$ ports within distance $\rho$;
--   3. *Interval cells are short:* every interval cell has length at most $\ell$;
--   4. *Buffer length:* the buffer cells have total length at most $8\ell|S|$;
--   5. *Number of interval cells:* there are at most $K(S)/\ell+4|S|$ interval cells.
--
--   Here $\delta=6|S|/G$. These are the properties used throughout Section 8: Claims 8.2, 8.4, 8.7, 8.12, 8.15 and the $12r$ loss per interval cell.
--
--   **Formalization Note** The conclusion is the structure `MTSPS8.PortDensity Co' dec ℓ δ βbuf κ` of `MTSPR_MATH3`, with $\delta=6|S|/G$, $\beta_{\mathrm{buf}}=8\ell|S|$ and $\kappa=4|S|$. The hypothesis $2\le m$ (the core has at least two nodes) is necessary: a one-node core has no edge, hence no cells.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 6 (cell decomposition, p.21), with the port-density facts used in Section 8 (Claims 8.2, 8.4, 8.15) and the interval-cell count at the end of Section 8.1

import Mathlib
import Definitions.hex_c4.hex_d4.Def_MTSPR_MATH4

open scoped Classical

namespace MetricTSPSublinear

theorem cell_decomposition_exists {n : ℕ} {I : MTSPS8.Inst n} (Co : MTSPS8.Core I) (hm : 2 ≤ Co.m) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (G : ℕ) (hG : 0 < G) (μ' : ℝ) (hμ' : 0 < μ') :
    ∃ (Co' : MTSPS8.Core I) (emb : Fin Co.m → Fin Co'.m),
      Co'.S = Co.S ∧ Co'.N = Co.N ∧ Co'.r = Co.r ∧ Co'.θ = Co.θ ∧ MTSPS8.IsSubdiv Co.C Co'.C emb ∧
      (∀ v, Co'.q v = emb (Co.q v)) ∧ Co'.μ ≤ μ' ∧
      ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (dec : Ω → MTSPS8.CellDec Co'),
        MTSPS8.PortDensity Co' dec ℓ (6 * Co.S.card / G) (8 * ℓ * Co.S.card) (4 * Co.S.card) := by sorry

end MetricTSPSublinear
