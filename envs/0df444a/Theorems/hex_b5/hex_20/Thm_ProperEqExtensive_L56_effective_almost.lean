-- Prove2me | Theorems.hex_b5.hex_20.Thm_ProperEqExtensive_L56_effective_almost
-- name    : ProperEqExtensive.L56.effective_almost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:36:51.122565+00:00
-- url     : https://prove2.me/theorems/b520c141-2a80-5b25-9a1c-3306f090dd06
-- title:
--   Lemma 5.6, almost-fixed-point form (thresholds in the corrected order)
-- statement:
--   This is Lemma 5.6 in the form stated in the paper, for $\varepsilon'$-almost fixed points, with the two thresholds taken in the order in which the statement is true.
--
--   Let $F$ be an arithmetic circuit with gates $+,-,\times,\max,\min$ and rational constants. It has $1+n$ inputs $(\varepsilon,x_1,\dots,x_n)$ and $n$ outputs, and we write $F_\varepsilon(x)$ for its output on input $(\varepsilon,x)$. Let $\delta>0$ and $\varepsilon>0$ be rationals. There is a constant $c$ such that the following holds. Suppose
--
--   $$
--   \varepsilon\le 2^{-2^{|F,\delta|^c+c}}\qquad\text{and}\qquad 0<\varepsilon'\le 2^{-2^{|F,\delta,\varepsilon|^c+c}},
--   $$
--
--   where $|\cdot|$ denotes encoding length. Let $x\in[0,1]^n$ be an $\varepsilon'$-almost fixed point of $F_\varepsilon$, that is, $\|F_\varepsilon(x)-x\|_2\le\varepsilon'$. Then there is a point $w$ with $\|x-w\|_2\le\delta$ which is a limit point of exact fixed points of $F_{\varepsilon''}$ in $[0,1]^n$ as $\varepsilon''\to0^+$. Precisely, for every $\eta>0$ there are $\varepsilon''\in(0,\eta)$ and $x''\in[0,1]^n$ with $F_{\varepsilon''}(x'')=x''$ and $\|w-x''\|_2<\eta$.
--
--   The printed lemma asks for both $\varepsilon$ and $\varepsilon'$ to be below a threshold depending only on $\delta$ and the size of the circuit. That version is false: for $F_\varepsilon(x)=(1-\varepsilon)x$ the point $x=1$ is an $\varepsilon$-almost fixed point, while the only limit of fixed points is $0$ (platform theorem `ProperEqExtensive.L56.uniform_eps_fails`). Here the almost-fixedness threshold for $\varepsilon'$ may also depend on the bit length of $\varepsilon$, which is how the lemma is used in the proof of Theorem 5.7.
--
--   **Formalization Note** Inputs are functions $\mathbb N\to\mathbb R$; input $0$ carries $\varepsilon$ and inputs $1,\dots,n$ carry $x$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 5.6, p. 15 (PDF p. 17), almost-fixed-point form; quantifier order corrected (cf. ProperEqExtensive.L56.uniform_eps_fails).

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.L56

open ProperEqExtensive

theorem effective_almost : ∃ c : ℕ, ∀ (F : Circuit) (n : ℕ) (δ ε : ℚ), F.HasShape (1 + n) n →
    0 < δ → 0 < ε →
    (ε : ℝ) ≤ (1 / 2 : ℝ) ^ (2 ^ ((encCircuit F ++ encRat δ).length ^ c + c)) →
    ∀ ε' : ℝ, 0 < ε' →
    ε' ≤ (1 / 2 : ℝ) ^ (2 ^ ((encCircuit F ++ encRat δ ++ encRat ε).length ^ c + c)) →
    ∀ v : ℕ → ℝ, (∀ k, 1 ≤ k → k < 1 + n → v k ∈ Set.Icc (0 : ℝ) 1) →
      ∑ o ∈ Finset.range n, (F.outVal (Function.update v 0 ε) o - v (1 + o)) ^ 2 ≤ ε' ^ 2 →
      ∃ w : ℕ → ℝ, ∑ k ∈ Finset.range n, (v (1 + k) - w (1 + k)) ^ 2 ≤ (δ : ℝ) ^ 2 ∧
        ∀ η : ℝ, 0 < η → ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < η ∧ ∃ v' : ℕ → ℝ,
          (∀ k, 1 ≤ k → k < 1 + n → v' k ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ o, o < n → F.outVal (Function.update v' 0 ε'') o = v' (1 + o)) ∧
          ∑ k ∈ Finset.range n, (w (1 + k) - v' (1 + k)) ^ 2 < η ^ 2 := by sorry

end ProperEqExtensive.L56
