-- Prove2me | Theorems.hex_4d.hex_07.Thm_CarbonPricingTraffic_section_5_3_price_nonunique
-- name    : CarbonPricingTraffic.section_5_3_price_nonunique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T02:21:05.414046+00:00
-- url     : https://prove2.me/theorems/4d07f300-17cd-5f3d-aa33-45ffffb1e4ed
-- title:
--   Market equilibrium prices need not be unique: an instance with price set $[0,1]$
-- statement:
--   A tradable credit scheme $(B,g)$ issues $B\ge0$ credits and charges $g_{i,p}\ge0$ credits per unit of flow on path $p$ of commodity $i$. A pair $(x,\lambda)$ with $\lambda\ge0$ is a market equilibrium if
--   $$
--   x\in\mathrm{WE}(\lambda),\qquad G(x)\le B,\qquad \lambda\,(G(x)-B)=0,
--   $$
--   and $\lambda$ is then a market equilibrium price.
--
--   Consider one commodity of demand $1$ routed on two parallel paths:
--
--   1. path $0$ has travel time $0$ and credit charge $1$;
--   2. path $1$ has travel time $1$ and credit charge $0$;
--
--   and let $B=1$. The scheme is feasible, and the set of its market equilibrium prices is exactly the interval
--   $$
--   \{\lambda\in\mathbb R:\ \lambda\text{ is a market equilibrium price}\}=[0,1].
--   $$
--
--   This makes concrete the remark (attributed to Yang and Wang) that the market equilibrium price need not be unique. Lemma 5.6 characterizes the set of market equilibrium prices as a closed interval $[\underline\lambda,\overline\lambda]$; here $\underline\lambda=0$ and $\overline\lambda=1$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3, p. 34 ('As discussed by Yang and Wang [62], the market equilibrium price may not be unique')

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme

namespace CarbonPricingTraffic

/-- **Market equilibrium prices need not be unique** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3, p. 34, remark before
Lemma 5.6). One commodity of demand `1` on two parallel paths: path `0` has travel time `0` and
credit charge `1`, path `1` has travel time `1` and credit charge `0`, and `B = 1` credit is issued.
This tradable credit scheme is feasible, and its set of market equilibrium prices is exactly the
nondegenerate interval `[0, 1]`. -/
theorem section_5_3_price_nonunique :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun _ ip => if ip.2 = 0 then 0 else 1
    let g0 : N.Path → ℝ := fun ip => if ip.2 = 0 then 1 else 0
    (∀ ip, 0 ≤ g0 ip) ∧ (∃ x ∈ N.feasible, N.G1 g0 x ≤ 1) ∧
      ∀ t : ℝ, N.IsMarketEqPrice τ g0 1 t ↔ t ∈ Set.Icc (0 : ℝ) 1 := by sorry

end CarbonPricingTraffic
