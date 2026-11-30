-- Prove2me | Theorems.hex_ce.hex_9d.Thm_BramsonQueueing_Classical_PF_network_balance
-- name    : BramsonQueueing.Classical.PF.network_balance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:09:27.297542+00:00
-- url     : https://prove2.me/theorems/ce9da9c6-d285-41f8-975b-5cbac4c0a9c1
-- title:
--   Global balance of the product law for a network of quasi-reversible nodes
-- statement:
--   Consider a network of nodes $N_j$, $j\in J$, each with its own countable state space $S_j$, class $k$ being served at station $s(k)$, with open routing $R$ (external rates $\alpha_k$, routing probabilities $P_{k\ell}$, traffic $\lambda=(I-P^{\mathsf T})^{-1}\alpha$). Let $\pi_j$ be finite weights on $S_j$ satisfying, for each station $j$,
--
--   1. the reversed-arrival identities $\sum_{x'}\pi_j(x')\,q^{j}_k(x',x)=\lambda_k\pi_j(x)$ for every class $k$ of station $j$ and every $x\in S_j$;
--   2. the partial balance $\sum_{x'}\pi_j(x')\big(q^j_{\mathrm{int}}(x',x)+\sum_k\lambda_k\beta^j_k(x',x)\big)=\pi_j(x)\big(\sum_k\sum_y q^j_k(x,y)+\sum_y q^j_{\mathrm{int}}(x,y)\big)$.
--
--   Then the product $\pi(x)=\prod_j\pi_j(x_j)$ satisfies the global balance equations of the network:
--
--   $$\sum_{x\neq y}\pi(x)\,q(x,y)=\pi(y)\sum_{x\neq y}q(y,x)\qquad\text{for all }y,$$
--
--   where $q$ is the network rate of (2.48)–(2.52): external arrivals, exits, internal moves, and routed transitions (a removal at class $k$ followed by an insertion at class $\ell$, summed over intermediate states, including returns to the same station or class).
--
--   This is the algebraic core of the demonstration of Theorem 2.11 (Bramson, Section 2.5), which combines quasi-reversibility of the nodes with the traffic equations $\lambda_\ell=\alpha_\ell+\sum_k\lambda_kP_{k\ell}$ and $\sum_k\lambda_k(1-\sum_\ell P_{k\ell})=\sum_k\alpha_k$.
-- source:
--   Bramson, Stability of Queueing Networks (LNM 1950, 2008), Ch. 2, Theorem 2.11 and its demonstration, (2.48)-(2.53) pp. 44-48 (PDF pp. 52-56)

import Definitions.hex_ba.hex_3f.Def_BramsonQueueing_Classical_Network

open scoped NNReal ENNReal
namespace BramsonQueueing.Classical

theorem PF.network_balance {J C : Type*} [Fintype J] [Fintype C] {S : J → Type*}
    [∀ j, Countable (S j)]
    (station : C → J) (N : ∀ j, Node (S j) C) (R : Routing C)
    (hR : R.Valid) (hN : ∀ j, (N j).Valid)
    (hcls : ∀ j k, k ∈ (N j).classes ↔ station k = j)
    (π : ∀ j, S j → ℝ≥0∞) (hfin : ∀ j x, π j x ≠ ⊤)
    (h1 : ∀ j k, k ∈ (N j).classes → ∀ x,
      ∑' x', π j x' * (N j).remove k x' x = R.traffic k * π j x)
    (h2 : ∀ j x, ∑' x', π j x' * ((N j).internal x' x + ∑ k, R.traffic k * (N j).insert k x' x) =
      π j x * ((∑ k, ∑' y, (N j).remove k x y) + ∑' y, (N j).internal x y)) (y : ∀ j, S j) :
    ∑' x, (∏ j, π j (x j)) * offRate (network station N R).rate x y =
      (∏ j, π j (y j)) * exitRate (network station N R).rate y := by sorry

end BramsonQueueing.Classical
