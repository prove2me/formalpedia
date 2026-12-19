-- Prove2me | Theorems.hex_bb.hex_b1.Thm_ProperEqExtensive_Sec2_tendsto_iff_profDist
-- name    : ProperEqExtensive.Sec2.tendsto_iff_profDist
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:19:04.376492+00:00
-- url     : https://prove2.me/theorems/bbb11d3a-b091-5888-921e-c567902c0385
-- title:
--   Coordinatewise convergence of profiles is convergence in Euclidean distance
-- statement:
--   Let $\Gamma$ be an extensive-form game in sequence form, and let $\operatorname{dist}(x,y)=\bigl(\sum_i\sum_{\sigma\in\Sigma_i}(x_i[\sigma]-y_i[\sigma])^2\bigr)^{1/2}$ be the Euclidean distance between profiles used in Section 2.2.2. For a sequence of profiles $x^{(t)}$ and a profile $x$,
--
--   $$x^{(t)}\to x\ \text{coordinatewise}\quad\Longleftrightarrow\quad \operatorname{dist}(x^{(t)},x)\to0 .$$
--
--   The limit-based definitions of perfect, proper and sequentially proper equilibria are stated with coordinatewise convergence, while the computational problems of Section 2.2.2 measure approximation in Euclidean distance. This lemma shows the two notions of closeness agree, so equilibrium definitions and $\delta$-near solution concepts can be translated into each other.
--
--   **Formalization Note** Coordinatewise convergence is `Tendsto xt atTop (𝓝 x)` in the product topology on `EFG.Profile`, and the distance is `EFG.profDist`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.2.2, p. 6 (PDF p. 8): Euclidean distance delta for approximate solutions; Definition 2.5 and Section 4 limit definitions.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

open Filter Topology

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem tendsto_iff_profDist (Γ : EFG) (xt : ℕ → Γ.Profile) (x : Γ.Profile) :
    Tendsto xt atTop (𝓝 x) ↔ Tendsto (fun t => Γ.profDist (xt t) x) atTop (𝓝 0) := by sorry

end ProperEqExtensive.Sec2
