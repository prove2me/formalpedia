-- Prove2me | Theorems.hex_a9.hex_7e.Thm_PottsCIZeroFree_Supplement_polydisc_high_girth
-- name    : PottsCIZeroFree.Supplement.polydisc_high_girth
-- status  : Proved
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T14:09:25.858271+00:00
-- url     : https://prove2.me/theorems/a97eb486-8972-5e1e-881e-e0e6efc7ddae
-- title:
--   Theorem 5.2, case (iii): Lee–Yang polydisc for $\Delta\ge3$, $q\ge\Delta+3$ and large girth
-- statement:
--   Let $q,\Delta$ be integers with $\Delta\ge3$ and $q\ge\Delta+3$. Then there is an integer $g_{\mathrm{LY}}=g_{\mathrm{LY}}(q,\Delta)\ge3$ such that, with $\mathcal G=\mathcal G_{\Delta,g_{\mathrm{LY}}}$ the class of finite simple graphs of maximum degree at most $\Delta$ and girth at least $g_{\mathrm{LY}}$ (an acyclic graph has girth $+\infty$), there is $\theta=\theta(q,\Delta)\in(0,1/2]$ such that, for every $G\in\mathcal G$ and every pinning $\tau:\Lambda\to[q]$ (proper or not),
--   $$\widehat Z^\tau_G(\lambda)\neq0\qquad\text{whenever }|\lambda_{u,c}-1|<\theta\quad(u\in V^\tau,\ c\in[q]),$$
--   where $\widehat Z^\tau_G(\lambda)$ is the normalized pinned field polynomial (38). If $\tau$ is proper on $G[\Lambda]$, then also the pinned field polynomial $Z^\tau_G(\lambda)\neq0$ under the same polydisc condition on $V^\tau\times[q]$ provided $\lambda_{v,\tau_v}\neq0$ for every $v\in\Lambda$; in particular $Z^\tau_G(\lambda)\neq0$ whenever $|\lambda_{u,c}-1|<\theta$ for every vertex $u\in V$ and every color $c\in[q]$.
--
--   This is case (iii) of Theorem 5.2. In the paper's proof it follows from Proposition 5.1 (field transfer) with the coupling-independence input at $x=0$ supplied by the large-girth influence decay of [CLMM23, Theorem 5.10, Lemmas 5.13–5.14].
--
--   **Formalization Note** The conclusion is the definition `PolydiscZeroFree` used by `PottsCIZeroFree.Supplement.theorem_5_2`, with the same encodings ($q,\Delta$ natural numbers, real thresholds, `lam : V → Fin q → ℂ`, girth as Mathlib's `SimpleGraph.egirth : ℕ∞`); $\theta$ (and $g_{\mathrm{LY}}$) are chosen after $(q,\Delta)$ and before the graph. This statement is one case of the proof of Theorem 5.2, isolated so that Theorem 5.2 follows from its four cases by the integrality argument of that proof.
-- source:
--   Shao, Shi, Coupling Independence Implies Zero-Freeness, arXiv:2610.12456 (PDF sha256 831a1633…), Theorem 5.2, p.27 (PDF p.29), and its proof, pp.27–28 (PDF pp.29–30); case (iii): Proposition 5.1 (p.26) with [CLMM23, Theorem 5.10 and Lemmas 5.13, 5.14]

import Mathlib
import Definitions.hex_dc.hex_43.Def_PottsCIZeroFree_normPinnedPoly
import Definitions.hex_90.hex_a9.Def_PottsCIZeroFree_Supplement_fieldNormPinned

open Classical

namespace PottsCIZeroFree.Supplement

open PottsCIZeroFree

theorem polydisc_high_girth (q Δ : ℕ) (hΔ : 3 ≤ Δ) (hq : Δ + 3 ≤ q) :
    ∃ gLY : ℕ, 3 ≤ gLY ∧ ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧
      PolydiscZeroFree q
        (fun {V} [Fintype V] (G : SimpleGraph V) => MaxDegLE G Δ ∧ (gLY : ℕ∞) ≤ G.egirth) θ := by sorry

end PottsCIZeroFree.Supplement
