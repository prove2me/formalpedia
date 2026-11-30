-- Prove2me | Theorems.hex_6b.hex_ab.Thm_BramsonQueueing_Classical_PF_node_queue_balance
-- name    : BramsonQueueing.Classical.PF.node_queue_balance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:12:50.495668+00:00
-- url     : https://prove2.me/theorems/6bab8909-956d-582f-b1cc-f043e7e7dafa
-- title:
--   Global balance of the product-form law of an isolated station
-- statement:
--   Let $D$ be a valid station (homogeneous of Kelly type or symmetric with Erlang-mixture service), let $\alpha_k\in[0,\infty)$ be class arrival rates, and let $\pi$ be the product-form weights of (2.20)/(2.32) with these rates, assumed finite. Let $q$ be the jump rates of the isolated node with Poisson arrivals at rates $\alpha_k$: arrivals inserted according to $\beta$, stage completions and exits according to $\delta$ and $\phi$. Then the global balance equations of the node hold:
--
--   $$\sum_{x'\neq x}\pi(x')\,q(x',x)=\pi(x)\sum_{y\neq x}q(x,y)\qquad\text{for every queue state }x.$$
--
--   These are the balance equations (2.10) that Bramson verifies through Proposition 2.6 in the demonstrations of Theorems 2.7 and 2.8; here they follow from the reversed-arrival identity and the partial balance of the station.
-- source:
--   Bramson, Stability of Queueing Networks (LNM 1950, 2008), Ch. 2, balance equations (2.10) p. 23, demonstrations of Theorems 2.7 (pp. 29-31) and 2.8 (pp. 34-36), PDF pp. 31, 37-39, 42-44

import Definitions.hex_cd.hex_d3.Def_BramsonQueueing_Classical_Stations

open scoped NNReal ENNReal
namespace BramsonQueueing.Classical

theorem PF.node_queue_balance {C : Type*} [Fintype C] (D : Station C) (hD : D.Valid)
    (α : C → ℝ≥0∞) (hα : ∀ k, α k ≠ ⊤) (hfin : ∀ x, D.mass α x ≠ ⊤) (x : D.State) :
    ∑' x', D.mass α x' * offRate (D.node.queue α).rate x' x =
      D.mass α x * exitRate (D.node.queue α).rate x := by sorry

end BramsonQueueing.Classical
