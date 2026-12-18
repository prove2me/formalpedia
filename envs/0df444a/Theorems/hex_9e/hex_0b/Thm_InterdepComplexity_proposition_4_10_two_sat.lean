-- Prove2me | Theorems.hex_9e.hex_0b.Thm_InterdepComplexity_proposition_4_10_two_sat
-- name    : InterdepComplexity.proposition_4_10_two_sat
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:00:03.463522+00:00
-- url     : https://prove2.me/theorems/9e0b2b7b-a0d3-58bf-8b3e-030180886751
-- title:
--   Proposition 4.10 (proof): $R_D\le\alpha$ iff the 2-SAT formula over $DG(v)$ is satisfiable iff no forced-1 profile reaches a forced-0 profile
-- statement:
--   Reduction to 2-SAT in the proof of Proposition 4.10, in the sharpened form that the formula can be decided by a single reachability test.
--
--   Let $n=2$, let $\rho=(\rho_1,\rho_2)$ be positive performance ratios on the profiles $[k]^2$, let $\sigma$ be signal orderings, and write $a\prec b$ for the relation of the constraint graph ($a\neq b$ and $b$ is reachable from $a$). Let $G$ be any directed graph on vertices $\{0,1,2,\dots\}$ which represents $\prec$, in the sense that the profile $s=(s_1,s_2)$ is the vertex $s_1k+s_2$ and, for all profiles $a,b$,
--
--   $$
--   a\prec b \iff a\neq b \text{ and there is a nonempty path from } a \text{ to } b \text{ in } G .
--   $$
--
--   The graph $DG(v)$ of the DG procedure is such a graph, and so is the output graph of Lemma 4.9. Its extra vertices are the dummy vertices. Fix $\alpha>0$ and consider the 2-CNF formula in the Boolean variables $\tilde x_1(u)$, one for every vertex $u$ of $G$:
--
--   1. $\neg\tilde x_1(u)\vee\tilde x_1(w)$ for every arc $(u,w)$ of $G$;
--   2. $\neg\tilde x_1(s)$ for every profile $s$ with $\rho_1(s)<1/\alpha$;
--   3. $\tilde x_1(s)$ for every profile $s$ with $\rho_2(s)<1/\alpha$.
--
--   Then the following three conditions are equivalent:
--
--   1. there is a deterministic truthful mechanism $x\in TD(\sigma)$ with approximation ratio $R(\rho,x)\le\alpha$;
--   2. the formula is satisfiable;
--   3. there are no profiles $a,b$ with $\rho_2(a)<1/\alpha$ and $\rho_1(b)<1/\alpha$ such that $b$ is reachable from $a$ in $G$ (a path of length zero, $a=b$, also counts).
--
--   The equivalence of 1 and 2 is the paper's claim (p. 19). The equivalence with 3 says that this particular 2-SAT instance, whose clauses are implications along arcs plus unit clauses, is decided by one multi-source graph search. This is how $R^*_D(v)\le\alpha$ is tested in $O(k^2)$ time once $DG(v)$ is built.
--
--   **Formalization Note.** Agents $1,2$ of the paper are `0, 1 : Fin 2`. The mechanism is in `detTruthful σ` and its ratio is `ratioD ρ x`. A truth assignment is a function `y : ℕ → Bool` on all vertices, so dummy vertices may be any natural numbers. The statement holds for arbitrary positive ratios $\rho$ and orderings $\sigma$, in particular for $\rho=$ `valueRatios v`, $\sigma=$ `valueOrders v`, and for the cost counterparts.
-- source:
--   Loiseau, Mauras, Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, proof of Proposition 4.10 (Reduction to 2-SAT), p. 19 (PDF p. 20): the 2-CNF formula over V(v) and the claim that an alpha-approximate deterministic mechanism exists iff it is satisfiable.

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents

namespace InterdepComplexity

theorem proposition_4_10_two_sat {k : ℕ} (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k)
    (hρ : ∀ i s, 0 < ρ i s) (α : ℝ) (hα : 0 < α) (G : ℕ → ℕ → Prop)
    (hG : ∀ a b : Profile 2 k, Prec σ a b ↔
      a ≠ b ∧ Relation.TransGen G ((a 0 : ℕ) * k + a 1) ((b 0 : ℕ) * k + b 1)) :
    ((∃ x ∈ detTruthful σ, ratioD ρ x ≤ α) ↔
      ∃ y : ℕ → Bool,
        (∀ u w, G u w → (!(y u) || y w) = true) ∧
        (∀ s : Profile 2 k, ρ 0 s < 1 / α → y ((s 0 : ℕ) * k + s 1) = false) ∧
        (∀ s : Profile 2 k, ρ 1 s < 1 / α → y ((s 0 : ℕ) * k + s 1) = true)) ∧
    ((∃ x ∈ detTruthful σ, ratioD ρ x ≤ α) ↔
      ∀ a b : Profile 2 k, ρ 1 a < 1 / α → ρ 0 b < 1 / α →
        ¬ Relation.ReflTransGen G ((a 0 : ℕ) * k + a 1) ((b 0 : ℕ) * k + b 1)) := by sorry

end InterdepComplexity
