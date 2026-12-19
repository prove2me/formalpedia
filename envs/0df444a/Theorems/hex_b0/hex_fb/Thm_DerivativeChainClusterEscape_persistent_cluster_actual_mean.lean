-- Prove2me | Theorems.hex_b0.hex_fb.Thm_DerivativeChainClusterEscape_persistent_cluster_actual_mean
-- name    : DerivativeChainClusterEscape.persistent_cluster_actual_mean
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:17:06.347171+00:00
-- url     : https://prove2.me/theorems/b0fb1f47-70a3-5a9f-8a16-dfa1eb4f80d5
-- title:
--   The root path of a persistent cluster is a mean-preserving probability law
-- statement:
--   **Setting.** Let $p\in\mathbb C[X]$, $c\in\mathbb C$, $\varepsilon,G\in\mathbb R$ and $k,r,J\in\mathbb N$. The *persistent cluster* hypothesis says that for every $d\le J$, counting multiplicity, $p^{(d)}$ has exactly $k-d$ roots with $|w-c|\le\varepsilon$ and exactly $r$ roots with $|w-c|>\varepsilon$, and the latter all satisfy $|w-c|\ge G$.
--
--   Start at $x$ and move through roots of $p^{(J-1)},p^{(J-2)},\dots,p$. From $z$, the next root $w$ of $P$ is chosen with probability proportional to $m_P(w)/|w-z|^2$, where $m_P$ is multiplicity (if $P(z)=0$ the path stays at $z$). Let $\mathbb P_{\mathrm{esc}}$ be the probability that the path is ever outside the disk $|w-c|\le\varepsilon$ during these $J$ steps.
--
--   **Claim.** Assume $J\le k$ and that $x$ is a root of $p^{(J)}$. Then the path masses are nonnegative and sum to $1$, the $j$-th point of every path is a root of $p^{(J-j)}$, and the expected endpoint is $x$:
--   $$\mathbb E[z_J]=x .$$
-- source:
--   Derivative-chain formalization, Lean module EscapePersistent (October 2026).

import Mathlib
import Definitions.hex_62.hex_e0.Def_DerivativeChainAnalytic_ClusterEscapeStatements
set_option autoImplicit false
namespace DerivativeChainClusterEscape
end DerivativeChainClusterEscape

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial
open DerivativeChainClusterEscape

theorem DerivativeChainClusterEscape.persistent_cluster_actual_mean (p : ℂ[X]) (x c : ℂ) (ε G : ℝ) (k r J : ℕ)
    (hJ : J≤k) (hx : x∈((Polynomial.derivative^[J]) p).roots)
    (hpersist : PersistentCluster p c ε G k r J) :
    (∑ i : RootTraces (outwardRow p J) J, traceMass (outwardRow p J) x J i)=1 ∧
      (∀ i : RootTraces (outwardRow p J) J, 0≤traceMass (outwardRow p J) x J i) ∧
      (∀ i : RootTraces (outwardRow p J) J, ∀ j,
        tracePath (outwardRow p J) x J i j∈((Polynomial.derivative^[J-j.val]) p).roots) ∧
      (∑ i : RootTraces (outwardRow p J) J,
        (traceMass (outwardRow p J) x J i:ℂ)*
          tracePath (outwardRow p J) x J i (Fin.last J))=x := by sorry
