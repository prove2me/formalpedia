-- Prove2me | Theorems.hex_90.hex_1c.Thm_ProperEqExtensive_Sec21_seqPoly_eq_behavioral
-- name    : ProperEqExtensive.Sec21.seqPoly_eq_behavioral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:37:50.383234+00:00
-- url     : https://prove2.me/theorems/901c5e4e-4b37-51cf-847e-f4eeabc4ac5f
-- title:
--   Sequence-form polytope $=$ sequence forms of behavioral strategies
-- statement:
--   The sequence-form polytope is exactly the set of sequence forms of behavioral strategies (Romanovskii 1962, von Stengel 1996).
--
--   Consider a tree-form decision problem. A behavioral strategy $\beta$ assigns to every decision point $j$ a probability distribution $\beta(\cdot\mid j)$ over its actions $A_j$. Its sequence form is the vector
--
--   $$
--   x[\sigma]=\prod_{ja\,\preceq\,\sigma}\beta(a\mid j)\qquad(\sigma\in\Sigma),
--   $$
--
--   the product of the action probabilities along the path from the root to $\sigma$; in particular $x[\varnothing]=1$. Then
--
--   $$
--   \Big\{x:\ x[\varnothing]=1,\ x[p_j]=\sum_{a\in A_j}x[ja]\ (j\in J),\ x\ge0\Big\}
--   =\{\text{sequence forms of behavioral strategies}\}.
--   $$
--
--   This is the passage of Section 2.1 of the source: "The sequence form of $\beta_i$ is the vector $x_i$, where $x_i[\sigma]=\prod_{ja\preceq\sigma}\beta_i(a\mid j)$ … The strategy set $X_i$ of player $i$ is then the set of all possible sequence form strategies for player $i$. Romanovskii [1962] and von Stengel [1996] showed that $X_i$ … can be described by a system of linear constraints."
--
--   **Formalization Note** A behavioral strategy is encoded by $\beta:\Sigma\to\mathbb R_{\ge0}$, with $\beta(ja)$ the probability of action $a$ at $j$ and $\sum_{a\in A_j}\beta(ja)=1$; the value at the root is unused. The path product runs over the non-root ancestors $\tau$ of $\sigma$, including $\sigma$ itself, in the ancestor relation `TFDP.Anc`. The polytope is `TFDP.seqPoly`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.1, p. 6 (PDF p. 8), first paragraph (behavioral strategies, sequence form, and the linear description of X_i by Romanovskii 1962 and von Stengel 1996).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec21

open ProperEqExtensive Classical

theorem seqPoly_eq_behavioral (T : TFDP) :
    T.seqPoly = {x | ∃ β : Fin T.m → ℝ, (∀ σ, 0 ≤ β σ) ∧ (∀ j, ∑ a ∈ T.acts j, β a = 1) ∧
      ∀ σ, x σ = ∏ τ ∈ Finset.univ.filter (fun τ => τ ≠ T.root ∧ T.Anc τ σ), β τ} := by sorry

end ProperEqExtensive.Sec21
