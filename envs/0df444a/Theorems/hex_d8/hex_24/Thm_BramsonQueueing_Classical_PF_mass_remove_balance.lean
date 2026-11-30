-- Prove2me | Theorems.hex_d8.hex_24.Thm_BramsonQueueing_Classical_PF_mass_remove_balance
-- name    : BramsonQueueing.Classical.PF.mass_remove_balance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:09:20.214219+00:00
-- url     : https://prove2.me/theorems/d82443a5-9514-5a48-81a7-21b47b364187
-- title:
--   Reversed-arrival identity for a product-form station
-- statement:
--   Let $D$ be a valid station, $\alpha_k\in[0,\infty)$ class arrival rates and $\pi$ the (possibly unnormalized, by the factor $B^{-1}$) product-form weights of (2.20)/(2.32) with these rates. For every class $k$ of the station and every queue state $x$,
--
--   $$\sum_{x'}\pi(x')\,q^{D}_k(x',x)=\alpha_k\,\pi(x),$$
--
--   where $q^{D}_k(x',x)$ is the rate at which the node moves from $x'$ to $x$ by the exit of a class-$k$ job.
--
--   In words: in equilibrium, the flux into any state through class-$k$ departures equals $\alpha_k\pi(x)$. This is the reversed-arrival identity behind (2.23)–(2.24) and (2.45)–(2.46) in Bramson, Sections 2.3–2.5, i.e. quasi-reversibility of the isolated node expressed through partial balance (2.47).
--
--   **Formalization Note** The rate $q_k^D$ is `D.node.remove k`; the sum over $x'$ is over valid queue states, and different exit positions leading to the same state are added.
-- source:
--   Bramson, Stability of Queueing Networks (LNM 1950, 2008), Ch. 2, (2.23)-(2.24) p. 30, (2.37) p. 36 and (2.45)-(2.47) pp. 41-42 (PDF pp. 38, 44, 49-50)

import Definitions.hex_cd.hex_d3.Def_BramsonQueueing_Classical_Stations

open scoped NNReal ENNReal
namespace BramsonQueueing.Classical

theorem PF.mass_remove_balance {C : Type*} [Fintype C] (D : Station C) (hD : D.Valid)
    (α : C → ℝ≥0∞) (hα : ∀ k, α k ≠ ⊤) (k : C) (hk : k ∈ D.classes) (x : D.State) :
    ∑' x', D.mass α x' * D.node.remove k x' x = α k * D.mass α x := by sorry

end BramsonQueueing.Classical
