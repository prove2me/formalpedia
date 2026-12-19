-- Prove2me | Theorems.hex_98.hex_e2.Thm_InterdepComplexity_algorithm_1
-- name    : InterdepComplexity.algorithm_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:18:50.406483+00:00
-- url     : https://prove2.me/theorems/98e22949-7e49-5748-9281-bb23df80d7a9
-- title:
--   Algorithm 1 (ZaP) is correct: with no $\alpha$-deterministic conflict pair its output is in $TD(\sigma)$ with $R\le\alpha$
-- statement:
--   Correctness of Algorithm 1 (Zero as Possible), the deterministic case of Lemma 4.15, for $n=2$.
--
--   Let $\rho_1,\rho_2$ be ratios of two agents with $0<\rho_i(s)\le1$ and $\max(\rho_1(s),\rho_2(s))=1$ at every profile $s$; value and cost ratios both qualify. Let $\sigma$ be any signal orders, $\prec$ the relation of their constraint graph, and $\alpha\ge1$. Suppose there is no $\alpha$-deterministic conflict pair:
--
--   $$
--   \min\Bigl(\frac1{\rho_2(a)},\frac1{\rho_1(b)}\Bigr)\le\alpha\qquad\text{for all } a\prec b .
--   $$
--
--   Then the ZaP allocation
--
--   $$
--   x_1(s)=\mathbf 1\bigl[\exists\, c\preceq s:\ \rho_2(c)<1/\alpha\bigr],\qquad x_2=1-x_1,
--   $$
--
--   is a deterministic truthful allocation rule, $x\in TD(\sigma)$, and
--
--   $$
--   R(\rho,x)=\max_s\frac1{x_1(s)\rho_1(s)+x_2(s)\rho_2(s)}\le\alpha .
--   $$
--
--   In other words, Algorithm 1 never reaches its ERROR line.
--
--   **Formalization Note.** The allocation is `zapAlloc` from the definition `InterdepComplexity_ZaP`. `IsDetConflictPair` is Definition 4.12.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Algorithm 1 and proof of Lemma 4.15 (deterministic case), pp. 23-24 (PDF 24-25)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents
import Definitions.hex_e8.hex_b0.Def_InterdepComplexity_ZaP

namespace InterdepComplexity

theorem algorithm_1 {k : ℕ} (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k)
    (hρ : ∀ i s, 0 < ρ i s ∧ ρ i s ≤ 1) (hmax : ∀ s, ρ 0 s = 1 ∨ ρ 1 s = 1)
    (α : ℝ) (hα : 1 ≤ α) (hno : ∀ a b, ¬ IsDetConflictPair ρ σ α a b) :
    zapAlloc α ρ σ ∈ detTruthful σ ∧ ratioD ρ (zapAlloc α ρ σ) ≤ α := by sorry

end InterdepComplexity
