-- Prove2me | Theorems.hex_55.hex_08.Thm_RecoveryStorage3SUM_Tradeoff_collision_lower_bound
-- name    : RecoveryStorage3SUM.Tradeoff.collision_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:42:26.570243+00:00
-- url     : https://prove2.me/theorems/55082663-234d-5a15-8471-1e25c1024589
-- title:
--   Collision lower bound: $q(f)\ge 1/|\beta|$, i.e. $|\alpha|^2\le|\beta|\sum_r|f^{-1}(r)|^2$
-- statement:
--   A universal lower bound on collision probability, complementing Claim 4.2 (p.10) and the space analysis of Section 5.1 (p.14).
--
--   Let $f:\alpha\to\beta$ be any map between finite sets, and let $c_r=|f^{-1}(r)|$ be the size of the fibre over $r\in\beta$. Then
--
--   $$|\alpha|^2\ \le\ |\beta|\sum_{r\in\beta}c_r^2 .$$
--
--   Equivalently, for nonempty $\alpha$, the collision probability $q(f)=\Pr_{x,x'}[f(x)=f(x')]=\sum_r(c_r/|\alpha|)^2$ of independent uniform $x,x'\in\alpha$ is at least $1/|\beta|$.
--
--   The paper bounds the collision probability of each padded self-map $G^{(k)}_i:[2p]\to[2p]$ above, by $q\le1/p+\sum_rd_{i,r}^2/(4p^2)$ (Claim 4.2). This statement shows $q(G^{(k)}_i)\ge1/(2p)$ for every such map. So the $1/p$ term is necessary up to a factor $2$, whatever the loads. Through the Fiat–Naor space bound $\tilde O(\sqrt{N^3q/T})$ with $N=2p$, it accounts for the $\tilde O(Lp/\sqrt T)$ term in the total space of Section 5.1.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Claim 4.2 (collision probability q(G) of the padded self-map), p.10, and Section 5.1 (space O~(sqrt(Lp sum d^2 / T) + Lp/sqrt T)), p.14; matching lower bound

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Lower bound complementing Claim 4.2, p.10, and the space analysis of Section 5.1, p.14: for any
map `f : α → β` between finite types, `|α|² ≤ |β| · ∑_r |f⁻¹(r)|²`, i.e. the collision probability
satisfies `q(f) ≥ 1/|β|`. For the padded self-maps `G : [2p] → [2p]` this gives `q(G) ≥ 1/(2p)`,
so the `1/p`-order term of Claim 4.2, and with it the `Lp/√T` term of the total FN space, is
unavoidable up to a factor `2`. -/
theorem collision_lower_bound {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (f : α → β) :
    (Fintype.card α : ℝ) ^ 2 ≤
      Fintype.card β * ∑ r : β, ((Finset.univ.filter (fun x => f x = r)).card : ℝ) ^ 2 := by sorry

end RecoveryStorage3SUM.Tradeoff
