-- Prove2me | Theorems.hex_86.hex_1e.Thm_DerivativeChainClusterEscape_persistent_cluster_escape_interface_first_exit
-- name    : DerivativeChainClusterEscape.persistent_cluster_escape_interface_first_exit
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:48:34.351048+00:00
-- url     : https://prove2.me/theorems/861e972a-45f8-50c6-bfb5-760184df5776
-- title:
--   Escape, interface and first-exit bounds for a persistent root cluster
-- statement:
--   **Setting.** Let $p\in\mathbb C[X]$, $c\in\mathbb C$, $\varepsilon,G\in\mathbb R$ and $k,r,J\in\mathbb N$. The *persistent cluster* hypothesis says that for every $d\le J$, counting multiplicity, $p^{(d)}$ has exactly $k-d$ roots with $|w-c|\le\varepsilon$ and exactly $r$ roots with $|w-c|>\varepsilon$, and the latter all satisfy $|w-c|\ge G$.
--
--   Start at $x$ and move through roots of $p^{(J-1)},p^{(J-2)},\dots,p$. From $z$, the next root $w$ of $P$ is chosen with probability proportional to $m_P(w)/|w-z|^2$, where $m_P$ is multiplicity (if $P(z)=0$ the path stays at $z$). Let $\mathbb P_{\mathrm{esc}}$ be the probability that the path is ever outside the disk $|w-c|\le\varepsilon$ during these $J$ steps.
--
--   Let $H=\sum_{q=k-J+1}^kq^{-1}$. Let $F$ be the expected length of the edge on which the path first leaves the disk (zero if it never does). Let $I$ be the expected sum, over steps before escape, of the distance from the current point to the convex hull of the next polynomial's roots in the disk.
--
--   **Claim.** Assume $0\le\varepsilon<G$, $J\le k$, $p^{(J)}(x)=0$ with $x$ a listed root, $|x-c|\le\varepsilon$, and that all roots of $p$ lie in a disk of radius $R\ge0$. Then $0\le\mathbb P_{\mathrm{esc}}\le1$ and
--   $$\mathbb P_{\mathrm{esc}}\le\frac{4r\varepsilon^2}{(G-\varepsilon)^2}H,\qquad I\le\frac{4r\varepsilon^2}{G-\varepsilon}H,\qquad F\le2R\,\mathbb P_{\mathrm{esc}}\le2R\,\frac{4r\varepsilon^2}{(G-\varepsilon)^2}H .$$
-- source:
--   Derivative-chain formalization, Lean module EscapeSource (October 2026).

import Mathlib
import Definitions.hex_62.hex_e0.Def_DerivativeChainAnalytic_ClusterEscapeStatements
set_option autoImplicit false
namespace DerivativeChainClusterEscape
end DerivativeChainClusterEscape

set_option autoImplicit false
open scoped BigOperators
open Polynomial
open DerivativeChainClusterEscape

theorem DerivativeChainClusterEscape.persistent_cluster_escape_interface_first_exit (p : ℂ[X]) (x c o : ℂ)
    (ε G R : ℝ) (k r J : ℕ) (hε : 0≤ε) (hgap : ε<G) (hR : 0≤R) (hJ : J≤k)
    (hx : x∈((Polynomial.derivative^[J]) p).roots) (hxin : ‖x-c‖≤ε)
    (hpersist : PersistentCluster p c ε G k r J) (hdisk : ∀ w∈p.roots, ‖w-o‖≤R) :
    0≤escapeProbability (outwardRow p J) x c ε J ∧
    escapeProbability (outwardRow p J) x c ε J≤1 ∧
    escapeProbability (outwardRow p J) x c ε J≤
      (4*(r:ℝ)*ε^2/(G-ε)^2)*clusterHarmonic k J ∧
    predictableInterfaceCharge (outwardRow p J) x c ε J≤
      (4*(r:ℝ)*ε^2/(G-ε))*clusterHarmonic k J ∧
    expectedFirstExitEdgeCost (outwardRow p J) x c ε J≤
      2*R*escapeProbability (outwardRow p J) x c ε J ∧
    expectedFirstExitEdgeCost (outwardRow p J) x c ε J≤
      2*R*((4*(r:ℝ)*ε^2/(G-ε)^2)*clusterHarmonic k J) := by sorry
