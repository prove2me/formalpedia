-- Prove2me | Theorems.hex_c8.hex_9b.Thm_RecoveryStorage3SUM_Param_lemma_4_6
-- name    : RecoveryStorage3SUM.Param.lemma_4_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:42:09.483194+00:00
-- url     : https://prove2.me/theorems/c89bba58-49f7-4cab-aa96-540c35cad68d
-- title:
--   The unmarked residue class of a target is small w.h.p. (parametric)
-- statement:
--   Fix constants $H,\kappa$. There is $C>0$ with the following property. Let $|A|=|B|=n$, with entries and the target $c$ bounded by $H(n+2)^\kappa$. Let $R$ cover all $\tau$-heavy values, with $\tau\ge1$, and let $2\le R_p\le (n+2)^5$. Write $M_r$ for the set of unmarked pairs $(a,b)\in A\times B$ with $a+b\equiv_p r$, and $r=c\bmod p$. For a uniform prime $p\in[R_p,2R_p)$,
--
--   $$\Pr_p\bigl[|M_r|>2\tau\bigr]\le\frac{C n^2\log(n+2)}{R_p\,\tau}.$$
--
--   If moreover at least half of the attempts pass the load check, the same event has probability at most twice this bound under the law of accepted attempts.
--
--   This is a parametric version of the paper's Lemma 4.6. The real-valued parameters are replaced by integer parameters that a word RAM can compute, and every constant is uniform over all parameter values satisfying the hypotheses.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, §4 Lemma 4.6 (pp. 9–13), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_d1.hex_46.Def_RecoveryStorage3SUM_Param

set_option autoImplicit false

namespace RecoveryStorage3SUM.Param

open RecoveryStorage3SUM.Adaptive in
theorem lemma_4_6 (H κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B R : Finset ℤ) (c : ℤ) (τ Rp θ K L : ℕ), B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      PolyBounded H κ A.card c → HeavyCoveredP A B R τ → 1 ≤ τ → 2 ≤ Rp → (Rp : ℝ) ≤ ((A.card : ℝ) + 2) ^ 5 →
      unifProb (primeSpaceP Rp)
          (fun p => 2 * τ < (unmarkedClass A B R p (residue p c)).card) ≤
        C * (A.card : ℝ) ^ 2 * Real.log ((A.card : ℝ) + 2) / (Rp * τ) ∧
      (((attemptSpaceP A Rp K L).card : ℝ) ≤ 2 * ((passingAttemptsP A B R Rp θ K L).card : ℝ) →
        unifProb (passingAttemptsP A B R Rp θ K L)
            (fun x => 2 * τ < (unmarkedClass A B R x.1 (residue x.1 c)).card) ≤
          2 * (C * (A.card : ℝ) ^ 2 * Real.log ((A.card : ℝ) + 2) / (Rp * τ))) := by sorry

end RecoveryStorage3SUM.Param
