-- Prove2me | Theorems.hex_59.hex_d5.Thm_RecoveryStorage3SUM_Param_clean_prob
-- name    : RecoveryStorage3SUM.Param.clean_prob
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:41:44.651959+00:00
-- url     : https://prove2.me/theorems/59d526b2-3d2c-5f8b-8340-da68607b4fbd
-- title:
--   A random prime is clean for a fixed target w.h.p. (parametric)
-- statement:
--   Fix constants $H,\kappa$. There is $C>0$ with the following property. Let $A,B,R$ be finite sets of integers with $R\subseteq A$ and all entries bounded by $H(n+2)^\kappa$, where $n=|A|$. Let $c$ be a target with the same bound, and let $2\le R_p\le (n+2)^5$. For a uniformly random prime $p\in[R_p,2R_p)$,
--
--   $$\Pr_p\bigl[\exists\,c'\in R+B,\ c'\ne c,\ c'\equiv_p c\bigr]\le \frac{C\,|R|\,|B|\,\log(n+2)}{R_p}.$$
--
--   In the paper's terminology, the run is *clean* for $c$ except with this probability.
--
--   This is a parametric version of the paper's Claim in §4.2. The real-valued parameters are replaced by integer parameters that a word RAM can compute, and every constant is uniform over all parameter values satisfying the hypotheses.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, §4 Lemma Claim in §4.2 (pp. 9–13), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_d1.hex_46.Def_RecoveryStorage3SUM_Param

set_option autoImplicit false

namespace RecoveryStorage3SUM.Param

open RecoveryStorage3SUM.Adaptive in
theorem clean_prob (H κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B R : Finset ℤ) (c : ℤ) (Rp : ℕ),
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      PolyBounded H κ A.card c → R ⊆ A → 2 ≤ Rp → (Rp : ℝ) ≤ ((A.card : ℝ) + 2) ^ 5 →
      unifProb (primeSpaceP Rp) (fun p => ¬ CleanFor B R p c) ≤
        C * R.card * B.card * Real.log ((A.card : ℝ) + 2) / Rp := by sorry

end RecoveryStorage3SUM.Param
