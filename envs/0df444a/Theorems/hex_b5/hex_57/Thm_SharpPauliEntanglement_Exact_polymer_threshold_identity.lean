-- Prove2me | Theorems.hex_b5.hex_57.Thm_SharpPauliEntanglement_Exact_polymer_threshold_identity
-- name    : SharpPauliEntanglement.Exact.polymer_threshold_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:53:48.742062+00:00
-- url     : https://prove2.me/theorems/b557ca95-2511-50e1-973f-6ca68eb25250
-- title:
--   Polymer polynomial with shifts $s^{|\gamma|}w_A(\gamma)$ equals $Q_{G,A}(s)$
-- statement:
--   Let $G$ be a finite simple graph on $V=\{0,\dots,m-1\}$ and $A\le G$ a subgraph on the same vertex set (the red edges). For a vertex set $U$ let $w_A(U)=\prod_{C}\eta\,\alpha^{|C|-1}$, the product over the connected components $C$ of $A[U]$ with $|C|\ge2$ (with $\alpha=1+x_\Delta/2$, $\eta=1/3+x_\Delta/2$). For a real $s$ choose the polymer shifts $r_\gamma=s^{|\gamma|}w_A(\gamma)$. Then for every $S\subseteq V$,
--
--   $$\sum_{\substack{\Gamma\text{ compatible}\\ \gamma\subseteq S\ (\gamma\in\Gamma)}}\ \prod_{\gamma\in\Gamma}(-r_\gamma)\;=\;\sum_{U\subseteq S}(-1)^{c(G[U])}\,s^{|U|}\,w_A(U)=Q_{G,A}(s)\big|_{S},$$
--
--   where a compatible family is a set of pairwise disjoint, pairwise non-adjacent, nonempty connected vertex sets (the empty family included) and $c(G[U])$ is the number of connected components of $G[U]$.
--
--   This is the identity used after Eq. (3.19) of the source to rewrite the coefficient polynomial $Q_G(S)$ of the Gibbs decomposition as the colored component polynomial $Q_{G,A}$ of Eq. (3.20).
-- source:
--   Bobak T. Kiani, Sharp universal death of entanglement threshold for Pauli Hamiltonians, STOC 2027 submission #159, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/159.pdf, p. 10 Eq. (3.5) and p. 13 Eqs. (3.19)-(3.20)

import Definitions.hex_d6.hex_26.Def_SharpPauliEntanglement_Exact_Polymers

set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped BigOperators
namespace SharpPauliEntanglement.Exact

/-- Kiani, p. 13, Eq. (3.20): with shifts r_γ = s^|γ| w_A(γ), the compatible-family polynomial
(3.5) equals the component-weighted polynomial. -/
theorem polymer_threshold_identity {m : ℕ} (G A : SimpleGraph (Fin m)) (hred : A ≤ G)
    (Δ : ℕ) (s : ℝ) (S : Finset (Fin m)) :
    polymerPolynomial G (fun γ => s ^ γ.card * redWeight A Δ γ) S =
      weightedPolynomial G A Δ S s := by sorry

end SharpPauliEntanglement.Exact
