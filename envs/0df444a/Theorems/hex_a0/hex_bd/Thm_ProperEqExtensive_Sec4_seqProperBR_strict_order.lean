-- Prove2me | Theorems.hex_a0.hex_bd.Thm_ProperEqExtensive_Sec4_seqProperBR_strict_order
-- name    : ProperEqExtensive.Sec4.seqProperBR_strict_order
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:40:27.894937+00:00
-- url     : https://prove2.me/theorems/a0bd1c55-b1ed-58c8-946b-46b1571c5d2d
-- title:
--   $\varepsilon$-sequentially proper best responses ($\varepsilon<1$) are strictly $u^\ast$-monotone and monotone in $\varepsilon$
-- statement:
--   Let $X$ be the sequence-form polytope of a tree-form decision problem, $u$ a utility vector, and $u^\ast(\sigma)$ the value of LP (3). Let $x$ be an $\varepsilon$-sequentially proper best response to $u$ (Section 4): $x\in X$ is fully mixed and $x[\sigma]\le\varepsilon\,x[\sigma']$ whenever $u^\ast(\sigma)<u^\ast(\sigma')$. If $\varepsilon<1$ and $\varepsilon\le\varepsilon'$, then:
--
--   1. the reach probabilities strictly respect the $u^\ast$ order:
--   $$u^\ast(\sigma)<u^\ast(\sigma')\ \Longrightarrow\ x[\sigma]<x[\sigma'] ;$$
--   2. $x$ is also an $\varepsilon'$-sequentially proper best response.
--
--   Item 1 says that for $\varepsilon<1$ an $\varepsilon$-sequentially proper best response ranks sequences by how good it is to commit to them. Item 2 says the notion is monotone in $\varepsilon$.
--
--   **Formalization Note** The best-response notion is `TFDP.IsSeqProperBR`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 4, p. 10 (PDF p. 12): definition of eps-sequentially proper best responses.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem seqProperBR_strict_order (T : TFDP) (u : Fin T.m → ℝ) (ε ε' : ℝ) (hε : ε < 1)
    (hεε' : ε ≤ ε') (x : Fin T.m → ℝ) (hx : T.IsSeqProperBR u ε x) :
    (∀ σ σ', T.ustar u σ < T.ustar u σ' → x σ < x σ') ∧ T.IsSeqProperBR u ε' x := by sorry

end ProperEqExtensive.Sec4
