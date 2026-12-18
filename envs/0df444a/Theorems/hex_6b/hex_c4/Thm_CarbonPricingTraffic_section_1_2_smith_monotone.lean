-- Prove2me | Theorems.hex_6b.hex_c4.Thm_CarbonPricingTraffic_section_1_2_smith_monotone
-- name    : CarbonPricingTraffic.section_1_2_smith_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:13:41.980384+00:00
-- url     : https://prove2.me/theorems/6bc4ba2a-398a-5dba-bc62-5ac5876afa49
-- title:
--   Monotone costs: Minty's inequality, convex equilibrium set, uniqueness
-- statement:
--   Let $c:\mathbb R^P\to\mathbb R^P$ be a path cost function that is continuous on the set $F$ of feasible flows and **monotone** on $F$:
--   $$\langle c(x)-c(y),\,x-y\rangle\ \ge\ 0\qquad\text{for all }x,y\in F.$$
--   The Jacobian of $c$ need not be symmetric, so $c$ need not have a potential. Then:
--
--   1. (Minty's variational inequality) a feasible flow $x$ is a Wardrop equilibrium if and only if
--   $$\langle c(y),\,y-x\rangle\ \ge\ 0\qquad\text{for every }y\in F;$$
--   2. the set of Wardrop equilibria is nonempty, convex and compact;
--   3. if $c$ is **strictly** monotone on $F$, meaning $\langle c(x)-c(y),x-y\rangle>0$ for all distinct $x,y\in F$, then the Wardrop equilibrium is unique.
--
--   This is the variational-inequality theory of Smith for asymmetric travel times, cited in the related-work section. It extends the convexity of the equilibrium set from the potential case (Proposition 4.1) to all monotone costs. When $c=c^\lambda$ is a priced cost, it applies whenever the travel times and the price-weighted externalities are jointly monotone.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2 (Related work), p. 8 ('For the asymmetric case, Smith [54] provided a variational inequality and studied uniqueness of equilibria'); Lemma 3.1, p. 10; original: M. J. Smith, The existence, uniqueness and stability of traffic equilibria, Transportation Res. B 13 (1979)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Monotone costs: Minty's variational inequality, convexity and uniqueness of equilibria**
(Smith's variational-inequality approach, as cited in Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8: "For the asymmetric case,
Smith [54] provided a variational inequality and studied uniqueness of equilibria"; cf. Lemma 3.1,
p. 10). Let the cost `c` be continuous on `F` and monotone on `F`:
`⟨c(x) − c(y), x − y⟩ ≥ 0` for all `x, y ∈ F`. Then:
1. a feasible `x` is a Wardrop equilibrium iff `⟨c(y), y − x⟩ ≥ 0` for every feasible `y` (Minty);
2. the set of Wardrop equilibria is nonempty, convex and compact;
3. if `c` is strictly monotone on `F` (`⟨c(x) − c(y), x − y⟩ > 0` for distinct `x, y ∈ F`), the
   Wardrop equilibrium is unique. -/
theorem section_1_2_smith_monotone (N : Inst) (c : N.Flow → N.Flow)
    (hc : ContinuousOn c N.feasible)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (c x ip - c y ip) * (x ip - y ip)) :
    (∀ x ∈ N.feasible, N.IsWardrop c x ↔ ∀ y ∈ N.feasible, 0 ≤ ∑ ip, c y ip * (y ip - x ip)) ∧
    {x | N.IsWardrop c x}.Nonempty ∧ Convex ℝ {x | N.IsWardrop c x} ∧
    IsCompact {x | N.IsWardrop c x} ∧
    ((∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
        0 < ∑ ip, (c x ip - c y ip) * (x ip - y ip)) → ∃! x, N.IsWardrop c x) := by sorry

end CarbonPricingTraffic
