-- Prove2me | Theorems.hex_b2.hex_6e.Thm_ProperEqExtensive_L55_lcp_encodes_properBR
-- name    : ProperEqExtensive.L55.lcp_encodes_properBR
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:09:20.187691+00:00
-- url     : https://prove2.me/theorems/b26ef990-272f-50a8-b8ff-5d8e956fb36b
-- title:
--   Lemma 5.5: the LCP constraints encode $\epsilon$-sequentially proper best responses
-- statement:
--   This is the final step of the LCP of Lemma 5.5 for extensive-form polymatrix games: the complementarity constraints
--   $$[x_i[\sigma]-\epsilon\, x_i[\sigma']]^+\cdot[u^*_i[\sigma',\varnothing]-u^*_i[\sigma,\varnothing]]^+=0\qquad\forall\sigma,\sigma'$$
--   encode that $x_i$ is an $\epsilon$-sequentially proper best response.
--
--   Let $(\Sigma,\mathcal J)$ be a tree-form decision problem with $d=|\Sigma|$ sequences and sequence-form polytope $X$, let $u\in\mathbb R^\Sigma$, $\epsilon\in\mathbb R$ and $x\in\mathbb R^\Sigma$. Let $W_s[\sigma,\sigma']$ and $W_d[\sigma,j]$ satisfy the bottom-up system of Lemma 5.5 (with the immediate utility term):
--   1. $W_s[\sigma,\sigma']=u[\sigma']+\sum_{j\in C_{\sigma'}}W_d[\sigma,j]$;
--   2. $W_d[\sigma,j]=W_s[\sigma,ja]$ whenever $ja\preceq\sigma$;
--   3. $W_d[\sigma,j]=\max_{a\in A_j}W_s[\sigma,ja]$ whenever no action of $j$ lies on the path to $\sigma$.
--
--   Then the following are equivalent:
--   1. $x\in X$, $x\ge 2^{-d}\epsilon^d\mathbf 1$, and $[x[\sigma]-\epsilon x[\sigma']]^+\cdot[W_s[\sigma',\varnothing]-W_s[\sigma,\varnothing]]^+=0$ for all $\sigma,\sigma'$;
--   2. $x\in X$, $x\ge(\epsilon/2)^d\mathbf 1$, and $x[\sigma]\le\epsilon\,x[\sigma']$ whenever $u^*[\sigma]<u^*[\sigma']$.
--
--   Statement 2 is the system (4) of Section 4 (the definition of an $\epsilon$-sequentially proper best response, with the floor used after Lemma 4.1). The equivalence is the claim of the source that "these constraints encode the fact that $x_i$ is an $\epsilon$-sequentially proper best response for each $i$".
--
--   **Formalization Note** $[t]^+$ is `max t 0`, and statement 2 is `T.IsSeqProperBRFloor u ε x`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 5.5 (last constraint and the paragraph after it), p. 15 (PDF p. 17); system (4), p. 10.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.L55

open ProperEqExtensive

theorem lcp_encodes_properBR (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (x : Fin T.m → ℝ)
    (Ws : Fin T.m → Fin T.m → ℝ) (Wd : Fin T.m → Fin T.k → ℝ)
    (h1 : ∀ σ σ', Ws σ σ' = u σ' + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = σ'), Wd σ j)
    (h2 : ∀ σ j a, a ∈ T.acts j → T.Anc a σ → Wd σ j = Ws σ a)
    (h3 : ∀ σ j, (∀ a ∈ T.acts j, ¬ T.Anc a σ) →
      (∀ a ∈ T.acts j, Ws σ a ≤ Wd σ j) ∧ ∃ a ∈ T.acts j, Wd σ j = Ws σ a) :
    (x ∈ T.seqPoly ∧ (∀ σ, (ε / 2) ^ T.m ≤ x σ) ∧
      ∀ σ σ', max (x σ - ε * x σ') 0 * max (Ws σ' T.root - Ws σ T.root) 0 = 0) ↔
    T.IsSeqProperBRFloor u ε x := by sorry

end ProperEqExtensive.L55
