-- Prove2me | Theorems.hex_b7.hex_eb.Thm_RecoveryStorage3SUM_Param_corollary_4_11
-- name    : RecoveryStorage3SUM.Param.corollary_4_11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:42:13.563119+00:00
-- url     : https://prove2.me/theorems/b7eb0a07-64e9-4911-aaa4-1fc69833c9b9
-- title:
--   Every target has a clean, fully recovered run w.h.p. (parametric)
-- statement:
--   Fix constants $H,\kappa$. There is $C>0$ with the following property. Assume the hypotheses of the parametric Lemmas 4.6 and 4.10, together with $R\subseteq A$ and that at least half of the attempts pass the load check. Draw $J$ independent accepted runs, and let their $JKL$ inverters be correct except with probability $\eta$ each. Then the probability that some target $c$ bounded by $H(n+2)^\kappa$ has no run $j$ that is clean for $c$ and whose $\mathrm{Recover}(c\bmod p_j)$ returns exactly $M_{c\bmod p_j}$ is at most
--
--   $$\bigl(2H(n+2)^\kappa+1\bigr)\Bigl(2\Bigl(\frac{C|R|\,n\log(n+2)}{R_p}+\frac{Cn^2\log(n+2)}{R_p\tau}+2\tau\Bigl(\frac{2\tau}{L}\Bigr)^K\Bigr)\Bigr)^J+JKL\eta.$$
--
--   This is a parametric version of the paper's Corollary 4.11. The real-valued parameters are replaced by integer parameters that a word RAM can compute, and every constant is uniform over all parameter values satisfying the hypotheses.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, §4 Lemma 4.11 (pp. 9–13), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_d1.hex_46.Def_RecoveryStorage3SUM_Param

set_option autoImplicit false

namespace RecoveryStorage3SUM.Param

open Classical MeasureTheory RecoveryStorage3SUM.Adaptive in
theorem corollary_4_11 (H κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B R : Finset ℤ) (τ Rp θ J K L : ℕ), B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      R ⊆ A → HeavyCoveredP A B R τ → 1 ≤ τ → 4 * τ ≤ L → 2 ≤ Rp → (Rp : ℝ) ≤ ((A.card : ℝ) + 2) ^ 5 →
      B.card * ((A.card + L - 1) / L) ≤ 2 * Rp →
      ((attemptSpaceP A Rp K L).card : ℝ) ≤ 2 * ((passingAttemptsP A B R Rp θ K L).card : ℝ) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (build : Fin J × (Fin K × Fin L) → ℕ → (ℕ → ℕ) → Ω → ℕ → Option ℕ)
        (η : ℝ), 0 ≤ η → InverterLaw μ build η →
        unifAvg (acceptedRunsP A B R Rp θ J K L)
            (fun runs => μ.real {ω | ¬ ∀ c : ℤ, PolyBounded H κ A.card c →
              ∃ j, CleanFor B R (runs j).1 c ∧
                recoverOutput B R (toRun (runs j))
                    (runInverters B R (fun kl => build (j, kl)) (toRun (runs j)) ω)
                    L (residue (runs j).1 c) =
                  unmarkedClass A B R (runs j).1 (residue (runs j).1 c)}) ≤
          (2 * H * ((A.card : ℝ) + 2) ^ κ + 1) *
              (2 * (C * R.card * A.card * Real.log ((A.card : ℝ) + 2) / Rp +
                C * (A.card : ℝ) ^ 2 * Real.log ((A.card : ℝ) + 2) / (Rp * τ) + 2 * τ * ((2 * τ : ℝ) / L) ^ K)) ^ J +
            J * K * L * η := by sorry

end RecoveryStorage3SUM.Param
