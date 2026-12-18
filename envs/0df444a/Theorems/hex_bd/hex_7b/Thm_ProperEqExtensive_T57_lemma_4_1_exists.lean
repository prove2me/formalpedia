-- Prove2me | Theorems.hex_bd.hex_7b.Thm_ProperEqExtensive_T57_lemma_4_1_exists
-- name    : ProperEqExtensive.T57.lemma_4_1_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:24:57.456+00:00
-- url     : https://prove2.me/theorems/bd7b2227-faca-5c4f-af7a-23a6671f6d9c
-- title:
--   Lemma 4.1 (existence part): sequentially proper best responses with a single-exponential floor
-- statement:
--   Let $T$ be a tree-form decision problem with sequence set $\Sigma$, $d = |\Sigma|$, sequence-form polytope $X$, and let $u \in \mathbb R^{\Sigma}$ be a utility vector. For each sequence $\sigma$ let $u^*(\sigma) = \max\{\langle x,u\rangle : x \in X,\ x[\sigma]=1\}$.
--
--   For every $\varepsilon \in (0, 2/3]$ there is an $\varepsilon$-sequentially proper best response $x \in X$ to $u$ — that is, $x$ is fully mixed and
--
--   $$
--   u^*(\sigma) < u^*(\sigma') \implies x[\sigma] \le \varepsilon\, x[\sigma'] \quad\text{for all } \sigma,\sigma' \in \Sigma
--   $$
--
--   — such that moreover $x[\sigma] \ge (\varepsilon/2)^d$ for every sequence $\sigma$.
--
--   This is the existence half of Lemma 4.1; it guarantees that the linear feasibility program (4) used throughout Section 5 is feasible.
-- source:
--   arXiv:2602.10096v1 (Brian Hu Zhang et al., The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 4.1, first sentence, p. 10 (PDF p. 12), proof on pp. 10-11

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.T57

open ProperEqExtensive

theorem lemma_4_1_exists (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 2 / 3) :
    ∃ x, T.IsSeqProperBR u ε x ∧ ∀ σ, (ε / 2) ^ T.m ≤ x σ := by sorry

end ProperEqExtensive.T57
