-- Prove2me | Theorems.hex_d7.hex_b6.Thm_ProperEqExtensive_Sec4_ustar_anc_mono
-- name    : ProperEqExtensive.Sec4.ustar_anc_mono
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:51:38.448978+00:00
-- url     : https://prove2.me/theorems/d7b62625-fb87-5117-99d5-1a200cff5575
-- title:
--   $u^\ast$ decreases along the tree: $\tau\succeq\sigma\Rightarrow u^\ast(\sigma)\le u^\ast(\tau)\le u^\ast(\varnothing)$
-- statement:
--   Let $X$ be the sequence-form polytope of a tree-form decision problem, $u$ a utility vector, and $u^\ast(\sigma)=\max\{\langle x,u\rangle: x\in X,\ x[\sigma]=1\}$ the value of LP (3). If the sequence $\tau$ lies on the root-to-$\sigma$ path ($\tau\succeq\sigma$), then
--
--   $$u^\ast(\sigma)\le u^\ast(\tau),\qquad\text{and in particular}\qquad u^\ast(\sigma)\le u^\ast(\varnothing)=\max_{x\in X}\langle x,u\rangle .$$
--
--   Committing to reach a deeper sequence can only lower the best attainable value. The root value is the unconstrained optimum, and every sequence played by an optimal strategy has $u^\ast(\sigma)=u^\ast(\varnothing)$. This ordering of $u^\ast$ values is what the $\varepsilon$-sequentially proper best-response condition of Section 4 refines.
--
--   **Formalization Note** $\tau\succeq\sigma$ is `TFDP.Anc τ σ`, and $u^\ast$ is `TFDP.ustar`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 4, LP (3), p. 9 (PDF p. 11), and the partial order ⪰ of the tree-form decision problem (Section 2.1, p. 5).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem ustar_anc_mono (T : TFDP) (u : Fin T.m → ℝ) (τ σ : Fin T.m) (h : T.Anc τ σ) :
    T.ustar u σ ≤ T.ustar u τ ∧ T.ustar u σ ≤ T.ustar u T.root := by sorry

end ProperEqExtensive.Sec4
