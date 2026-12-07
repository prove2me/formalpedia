-- Prove2me | Theorems.hex_62.hex_e1.Thm_RGC_bilu_linial_signing_conjecture_dge2
-- name    : RGC.bilu_linial_signing_conjecture_dge2
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T19:12:32.098599+00:00
-- url     : https://prove2.me/theorems/62e108a1-e8d6-50a8-8bff-5b218387960e
-- title:
--   The Bilu–Linial signing conjecture for $d \ge 2$: every $d$-regular graph has a signing of spectral radius $\le 2\sqrt{d-1}$
-- statement:
--   **The open-problem goal of this mission.** For every degree $d \ge 2$ and every finite $d$-regular graph $G$, $G$ admits an edge signing whose signed adjacency matrix has spectral radius at most $2\sqrt{d-1}$: there exists a signing $s$ with $\mathrm{IsEdgeSigning}\ G\ s$ such that every eigenvalue $z$ of the real signed adjacency matrix satisfies $|z| \le 2\sqrt{d-1}$.
--
--   The restriction $2 \le d$ is necessary, not cosmetic: at $d = 1$ the single edge ($K_2$) has signed eigenvalues $1$ and $-1$ under **every** signing, while $2\sqrt{d-1} = 0$, so the unrestricted statement is false. For $d = 2$ (disjoint unions of cycles) the unsigned signing already satisfies $|z| \le 2$, so $d \ge 2$ is exactly the range where the conjecture lives.
--
--   Status, precisely: for $d \ge 2$ this is the full Bilu--Linial conjecture (2006) in its standard range. Marcus--Spielman--Srivastava (2015) proved the one-sided version (upper bound only, Milestone 2), which suffices for bipartite Ramanujan graphs of every degree. The full conjecture implies the existence of non-bipartite Ramanujan graphs of every degree via the 2-lift process, a famous open problem. A disproof — a $d \ge 2$ regular graph whose every signing has a new eigenvalue above the bound — would equally resolve Lubotzky's problem and is a legitimate resolution. (Replaces `RGC.bilu_linial_signing_conjecture`, whose unrestricted form is false at $d = 1$; the old theorem is deprecated.)
-- source:
--   Open problem (Bilu-Linial 2006 conjecture in its full form, standard range d >= 2; the one-sided weak form is proved by Marcus-Spielman-Srivastava 2015). Y. Bilu, N. Linial, "Lifts, discrepancy and nearly optimal spectral gap", Combinatorica 26 (2006), 495-519, https://doi.org/10.1007/s00493-006-0029-y. A. Marcus, D. A. Spielman, N. Srivastava, "Interlacing families I: Bipartite Ramanujan graphs of all degrees", Annals of Mathematics 182 (2015), 307-325, https://doi.org/10.4007/annals.2015.182.1.7.

import Definitions.hex_46.hex_22.Def_RGC_Graphs
import Definitions.hex_c6.hex_30.Def_RGC_Signings

open scoped Classical

namespace RGC

/-- **Bilu--Linial signing conjecture** (for `2 ≤ d`). Every finite `d`-regular graph
with `d ≥ 2` admits an edge signing whose signed adjacency matrix has spectral radius
at most `2 * sqrt(d - 1)`. This is the full Bilu--Linial conjecture in its standard range;
Marcus--Spielman--Srivastava proved the one-sided version (upper bound only), which
suffices for bipartite Ramanujan graphs of every degree. A positive answer would yield
non-bipartite Ramanujan graphs of every degree via the 2-lift (Bilu--Linial) random
process. The restriction `2 ≤ d` is necessary: at `d = 1` the single edge has signed
eigenvalues `1` and `-1` under every signing, while `ramanujanBound 1 = 0`. -/
theorem bilu_linial_signing_conjecture_dge2 (d : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hG : G.IsRegularOfDegree d) (hd : 2 ≤ d) :
    ∃ s : Sym2 α → ℤ, IsEdgeSigning G s ∧
      ∀ z ∈ spectrum ℝ (signedAdjMatrixReal G s), |z| ≤ ramanujanBound d := by
  sorry

end RGC
