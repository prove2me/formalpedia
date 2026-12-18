-- Prove2me | Theorems.hex_7d.hex_a7.Thm_ProperEqExtensive_L54_limit_floor_isNFProper_local
-- name    : ProperEqExtensive.L54.limit_floor_isNFProper_local
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:20:48.098578+00:00
-- url     : https://prove2.me/theorems/7da7a3bc-9e74-5b76-9af0-05ce1af4a194
-- title:
--   Limits of floored $\varepsilon$-sequentially proper equilibria (small $\varepsilon$ only) are proper
-- statement:
--   Let $\Gamma$ be an extensive-form game and let $\varepsilon_0>0$. Suppose that for every $\varepsilon\in(0,\varepsilon_0]$ the profile $f(\varepsilon)$ is an $\varepsilon$-sequentially proper equilibrium in the floored LP (4) sense: every player's strategy lies in her sequence-form polytope, every coordinate is at least $(\varepsilon/2)^{m_i}$, and
--
--   $$u^*_i(\sigma)<u^*_i(\sigma') \implies x_i[\sigma]\le\varepsilon\, x_i[\sigma'] .$$
--
--   Then every cluster point $x^*$ of $f(\varepsilon)$ as $\varepsilon\to0^+$ is a normal-form proper equilibrium of $\Gamma$.
--
--   This is the limit clause of Lemma 5.4, which converts a family of perturbed fixed points into an exact proper equilibrium (via Theorem 4.2). Compared with the version requiring the hypothesis on all of $(0,1]$, only small $\varepsilon$ matter. This is what is needed when the family comes from a parametric LP basis that is only known to be valid on an interval $(0,\hat\varepsilon]$.
--
--   **Formalization Note** The cluster point is expressed with `MapClusterPt` along the right neighbourhood filter of $0$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 5.4 (limit clause), p. 14, together with Theorem 4.2 (p. 10) and LP (4) (p. 9).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

open Filter Topology

namespace ProperEqExtensive.L54

open ProperEqExtensive

theorem limit_floor_isNFProper_local (Γ : EFG) (ε₀ : ℝ) (hε₀ : 0 < ε₀) (f : ℝ → Γ.Profile) (hf : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → Γ.IsEpsSeqProperEqFloor ε (f ε)) (xs : Γ.Profile) (hxs : MapClusterPt xs (𝓝[>] (0 : ℝ)) f) : Γ.IsNFProperEqPoint xs := by sorry

end ProperEqExtensive.L54
