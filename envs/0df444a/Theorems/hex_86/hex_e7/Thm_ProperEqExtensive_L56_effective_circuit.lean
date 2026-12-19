-- Prove2me | Theorems.hex_86.hex_e7.Thm_ProperEqExtensive_L56_effective_circuit
-- name    : ProperEqExtensive.L56.effective_circuit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:17:43.391759+00:00
-- url     : https://prove2.me/theorems/86e76f14-3962-584d-8afc-f9a60bcb029b
-- title:
--   Lemma 5.6 (effective): fixed points of $F_\epsilon$ for doubly-exponentially small $\epsilon$ are near limits of fixed points
-- statement:
--   This is Lemma 5.6 of the source in effective form, for parametrized algebraic circuits on the unit cube with exact fixed points ($\epsilon'=0$).
--
--   Let $F$ be an arithmetic circuit with gates $+,-,\times,\max,\min$ and rational constants, with $1+n$ inputs and $n$ outputs. Read it as a family of maps $F_\epsilon:\mathbb R^n\to\mathbb R^n$, $v\mapsto F(\epsilon,v)$, where input $0$ is the parameter $\epsilon$. Let $\delta>0$ be rational and let $L=|\langle F\rangle\langle\delta\rangle|$ be the total bit length.
--
--   **Claim.** There is a constant $c$, independent of $F$ and $\delta$, with the following property. Let $0<\epsilon\le 2^{-2^{L^c+c}}$, and let $v\in[0,1]^n$ be a fixed point of $F_\epsilon$, that is, $F(\epsilon,v)=v$. Then there is a point $w$ such that
--
--   1. $\|v-w\|_2\le\delta/2$, and
--   2. $w$ is a limit of fixed points of $F_{\epsilon'}$ in $[0,1]^n$ as $\epsilon'\to0^+$: for every $\eta>0$ there are $0<\epsilon'<\eta$ and a fixed point $v'\in[0,1]^n$ of $F_{\epsilon'}$ with $\|w-v'\|_2<\eta$.
--
--   The source states Lemma 5.6 for circuits on a bounded polyhedral domain, with thresholds $\epsilon,\epsilon'\ge\delta^{2^{O(d^3|G|)}}$. Its proof writes the statement as a first-order formula over the reals and applies the quantifier-elimination bounds used by Etessami et al. (2014, Lemma 4). Since $|G|$, $d$ and $\log(1/\delta)$ are at most $L$, those thresholds are at least $2^{-2^{\mathrm{poly}(L)}}$. Combined with the circuit of Lemma 5.4, this lemma gives FIXP$_a$ membership in Theorem 5.7(1).
--
--   **Formalization Note** Points are functions $\mathbb N\to\mathbb R$ whose coordinates $1,\dots,n$ carry $v$. Coordinate $0$ is overwritten by the parameter through `Function.update v 0 ε`, and output $o$ of the circuit is `F.outVal _ o`. Distances are taken over coordinates $1,\dots,n$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 5.6 and its proof (PDF p. 17), citing Etessami et al. 2014, Lemma 4; proof of Theorem 5.7(1) (PDF p. 18).

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.L56

open ProperEqExtensive

theorem effective_circuit : ∃ c : ℕ, ∀ (F : Circuit) (n : ℕ) (δ : ℚ), F.HasShape (1 + n) n → 0 < δ →
    ∀ ε : ℝ, 0 < ε → ε ≤ (1 / 2 : ℝ) ^ (2 ^ ((encCircuit F ++ encRat δ).length ^ c + c)) →
    ∀ v : ℕ → ℝ, (∀ k, 1 ≤ k → k < 1 + n → v k ∈ Set.Icc (0 : ℝ) 1) →
      (∀ o, o < n → F.outVal (Function.update v 0 ε) o = v (1 + o)) →
      ∃ w : ℕ → ℝ, ∑ k ∈ Finset.range n, (v (1 + k) - w (1 + k)) ^ 2 ≤ ((δ : ℝ) / 2) ^ 2 ∧
        ∀ η : ℝ, 0 < η → ∃ ε' : ℝ, 0 < ε' ∧ ε' < η ∧ ∃ v' : ℕ → ℝ,
          (∀ k, 1 ≤ k → k < 1 + n → v' k ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ o, o < n → F.outVal (Function.update v' 0 ε') o = v' (1 + o)) ∧
          ∑ k ∈ Finset.range n, (w (1 + k) - v' (1 + k)) ^ 2 < η ^ 2 := by sorry

end ProperEqExtensive.L56
