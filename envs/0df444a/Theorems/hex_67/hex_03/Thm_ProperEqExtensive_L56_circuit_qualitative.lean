-- Prove2me | Theorems.hex_67.hex_03.Thm_ProperEqExtensive_L56_circuit_qualitative
-- name    : ProperEqExtensive.L56.circuit_qualitative
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:21:40.233101+00:00
-- url     : https://prove2.me/theorems/6703463b-d833-5205-9497-3c36d806c3eb
-- title:
--   Lemma 5.6 (qualitative) for parametrized circuits on the cube
-- statement:
--   This is the qualitative form of Lemma 5.6 of the source for parametrized algebraic circuits on the unit cube: the threshold on $\epsilon$ exists but is not made explicit.
--
--   Let $F$ be an arithmetic circuit with gates $+,-,\times,\max,\min$ and rational constants, with $1+n$ inputs and $n$ outputs. Read it as the family $F_\epsilon(v)=F(\epsilon,v)$, where input $0$ is the parameter. Let $\delta>0$.
--
--   **Claim.** There is $\epsilon_0>0$, depending on $F$ and $\delta$, with the following property. Let $0<\epsilon\le\epsilon_0$, and let $v\in[0,1]^n$ be a fixed point of $F_\epsilon$. Then there is a point $w$ with
--
--   1. $\|v-w\|_2\le\delta/2$, and
--   2. for every $\eta>0$, some $0<\epsilon'<\eta$ and some fixed point $v'\in[0,1]^n$ of $F_{\epsilon'}$ satisfy $\|w-v'\|_2<\eta$.
--
--   In words, for small $\epsilon$ every fixed point of $F_\epsilon$ is close to a limit point of fixed points of $F_{\epsilon'}$ as $\epsilon'\to0^+$. The proof uses only continuity of circuits and compactness of the cube. The effective version, with $\epsilon_0\ge 2^{-2^{\mathrm{poly}(L)}}$, is the content of the source's quantifier-elimination argument and is what FIXP$_a$ membership in Theorem 5.7(1) needs.
--
--   **Formalization Note** The statement has the same shape as `ProperEqExtensive.L56.effective_circuit`, except that the threshold is existential.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 5.6 (PDF p. 17).

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.L56

open ProperEqExtensive

theorem circuit_qualitative (F : Circuit) (n : ℕ) (δ : ℝ) (hF : F.HasShape (1 + n) n) (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∀ v : ℕ → ℝ, (∀ k, 1 ≤ k → k < 1 + n → v k ∈ Set.Icc (0 : ℝ) 1) →
      (∀ o, o < n → F.outVal (Function.update v 0 ε) o = v (1 + o)) →
      ∃ w : ℕ → ℝ, ∑ k ∈ Finset.range n, (v (1 + k) - w (1 + k)) ^ 2 ≤ (δ / 2) ^ 2 ∧
        ∀ η : ℝ, 0 < η → ∃ ε' : ℝ, 0 < ε' ∧ ε' < η ∧ ∃ v' : ℕ → ℝ,
          (∀ k, 1 ≤ k → k < 1 + n → v' k ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ o, o < n → F.outVal (Function.update v' 0 ε') o = v' (1 + o)) ∧
          ∑ k ∈ Finset.range n, (w (1 + k) - v' (1 + k)) ^ 2 < η ^ 2 := by sorry

end ProperEqExtensive.L56
