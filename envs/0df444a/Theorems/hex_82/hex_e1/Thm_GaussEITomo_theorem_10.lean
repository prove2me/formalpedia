-- Prove2me | Theorems.hex_82.hex_e1.Thm_GaussEITomo_theorem_10
-- name    : GaussEITomo.theorem_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:58:01.652603+00:00
-- url     : https://prove2.me/theorems/82e1f246-3e0c-569f-bfe2-5e19e61a5581
-- title:
--   Theorem 10 — heterodyne tomography: $\frac12\|\rho(\hat V,\hat m)-\rho(V,m)\|_1\le4.3(2n+\mathrm{Tr}V^{-1})\chi/\sqrt N$ w.p. $\ge1-\delta$, and the sample size (S94)
-- statement:
--   Let $\hat r_1,\dots,\hat r_N$ be i.i.d. heterodyne outcomes of an $n$-mode Gaussian state $\rho(V,m)$ ($n\ge1$, $N\ge1$, $\delta\in(0,1)$), $\hat m=\hat\mu_h$ and $\hat V=2\hat\Sigma_h/(1-\zeta)-\mathbb 1$ with $\zeta=2\chi/\sqrt N+2\chi^2/N$, $\chi=\sqrt{2n}+\sqrt{2\log(2/\delta)}$.
--
--   1. (S93) If $\zeta<1$: with probability at least $1-\delta$, $\hat V$ is a valid covariance matrix and
--   $$\tfrac12\|\rho(\hat V,\hat m)-\rho(V,m)\|_1\le4.3\,(2n+\mathrm{Tr}V^{-1})\,\frac{\sqrt{2n}+\sqrt{2\log(2/\delta)}}{\sqrt N}.$$
--   2. (S94) For every $\varepsilon\in(0,1)$, $N>\big(\frac{4.3}{\varepsilon}(2n+\mathrm{Tr}V^{-1})(\sqrt{2n}+\sqrt{2\log(2/\delta)})\big)^2$ ensures, with probability at least $1-\delta$, that $\hat V$ is valid and $\frac12\|\rho(\hat V,\hat m)-\rho(V,m)\|_1\le\varepsilon$.
--   3. (S94) The threshold is $O\big(\frac{nE^2}{\varepsilon^2}\log\delta^{-1}\big)$ with $E=\mathrm{Tr}V/4+\|m\|_2^2/2$ the mean energy: there is an absolute $C>0$ with threshold $\le C\,nE^2\log(1/\delta)/\varepsilon^2$ for all $n\ge1$, $\varepsilon\in(0,1)$, $\delta\in(0,1/2]$, valid $V$ and $m\in\mathbb R^{2n}$.
--
--   Differences from the source:
--   - encoding: heterodyne samples of $\rho(V,m)$ → i.i.d. samples of the published Husimi law `hetLaw` of the state; reason: the heterodyne outcome law; on $\rho(V,m)$ it is $N(m,(V+\mathbb 1)/2)$ (S26)
--   - encoding: (S93) for every $N$ → (S93) under $\zeta<1$; reason: $\hat V=2\hat\Sigma_h/(1-\zeta)-\mathbb 1$ is undefined at $\zeta=1$ and not a valid estimate for $\zeta>1$; there $4.3(2n+\mathrm{Tr}V^{-1})\chi/\sqrt N>1$ exceeds every trace distance, so only undefined cases are excluded
--   - encoding: the Gaussian state $\rho(\hat V,\hat m)$ → every density operator with characteristic-function moments $(\hat m,\hat V)$ (`GaussianAt`); the event also contains validity of $\hat V$; reason: $\rho(\hat V,\hat m)$ exists and is unique exactly when $\hat V$ is a valid covariance matrix (p. 13); the paper's "valid estimate"
--   - encoding: "with probability at least $1-\delta$, P holds" → a measurable event of probability at least $1-\delta$ on which P holds (`WithProbAtLeast`); reason: the inner-measure form; it never uses the outer measure of a non-measurable set
--   - reading: $O\big(\frac{nE^2}{\varepsilon^2}\log(\delta^{-1})\big)$ → an absolute $C$ with threshold $\le CnE^2\log(1/\delta)/\varepsilon^2$ for $\delta\in(0,1/2]$, $E=\mathrm{Tr}V/4+\|m\|_2^2/2$; reason: $\log\delta^{-1}\to0$ as $\delta\to1$ while the threshold does not, so the bound is uniform only for $\delta$ bounded away from 1; $E$ is the energy by (S17)
-- source:
--   Bittel, Mele, Eisert, Mele, Energy-independent tomography of Gaussian states, arXiv:2508.14979v2, Theorem 10, pp. 23-24, Eqs. (S91)-(S94)

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_b8.hex_de.Def_GaussEITomo_Fock
import Definitions.hex_97.hex_52.Def_GaussEITomo_Sampling

open MeasureTheory
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)

namespace GaussEITomo

/-- **Theorem 10 (non-adaptive Gaussian state tomography via heterodyne measurements).**
arXiv:2508.14979v2, Theorem 10, pp. 23-24, Eqs. (S91)-(S94).

Let `r̂₁, …, r̂_N` be i.i.d. heterodyne outcomes of an `n`-mode Gaussian state `ρ(V, m)`, and
`m̂ = µ̂_h`, `V̂ = 2Σ̂_h/(1 − ζ) − 𝟙` with `ζ = 2χ/√N + 2χ²/N`, `χ = √(2n) + √(2 log(2/δ))`.
1. (S93) With probability at least `1 − δ`, `V̂` is a valid covariance matrix and
   `½‖ρ(V̂, m̂) − ρ(V, m)‖₁ ≤ 4.3 (2n + Tr V⁻¹)(√(2n) + √(2 log(2/δ)))/√N`.
2. (S94) For every `ε ∈ (0, 1)`, `N > ((4.3/ε)(2n + Tr V⁻¹)(√(2n) + √(2 log(2/δ))))²` ensures
   `½‖ρ(V̂, m̂) − ρ(V, m)‖₁ ≤ ε` (with `V̂` valid) with probability at least `1 − δ`.
3. (S94) This threshold is `O((nE²/ε²) log δ⁻¹)`, `E = Tr V/4 + ‖m‖²/2` the mean energy (S17):
   there is an absolute `C > 0` with threshold `≤ C n E² log(1/δ)/ε²` for all `n ≥ 1`,
   `ε ∈ (0, 1)`, `δ ∈ (0, 1/2]` and all valid `V` and `m`.

**Formalization Note.** Heterodyne outcomes have the law `hetLaw ρ` (Husimi law). `ρ(V̂, m̂)` is
any density operator with these moments (unique when `V̂` is valid); the event contains the
validity of `V̂`. Clause 1 assumes `ζ < 1`, where `V̂` is defined (for `ζ ≥ 1` the bound exceeds
the maximal trace distance `1`). In clause 3 the `O(log δ⁻¹)` is taken for `δ ≤ 1/2`, where
`log(2/δ) ≤ 2 log(1/δ)`. -/
theorem theorem_10 :
    (∀ (n : ℕ), 1 ≤ n → ∀ (ρ : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ)
      (V : OscillatorCovariance (Fin n)), GaussianAt ρ.coefficients m V →
      ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ (N : ℕ), 1 ≤ N → zeta (chi (2 * n) δ) N < 1 →
      WithProbAtLeast (Measure.pi fun _ : Fin N => hetLaw ρ.coefficients) (1 - δ) (fun r =>
        IsValidCov (hetEstimate n δ r).2 ∧
        ∀ σ : State (Occupation (Fin n)),
          GaussianAt σ.coefficients (hetEstimate n δ r).1 (hetEstimate n δ r).2 →
          BosonicLearn.traceDist σ.coefficients ρ.coefficients ≤
            ENNReal.ofReal (4.3 * (2 * n + (V⁻¹).trace) *
              (Real.sqrt (2 * n) + Real.sqrt (2 * Real.log (2 / δ))) / Real.sqrt N))) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (ρ : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ)
      (V : OscillatorCovariance (Fin n)), GaussianAt ρ.coefficients m V →
      ∀ (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ < 1 → ∀ (N : ℕ),
      ((4.3 / ε) * (2 * n + (V⁻¹).trace) *
          (Real.sqrt (2 * n) + Real.sqrt (2 * Real.log (2 / δ)))) ^ 2 < N →
      WithProbAtLeast (Measure.pi fun _ : Fin N => hetLaw ρ.coefficients) (1 - δ) (fun r =>
        IsValidCov (hetEstimate n δ r).2 ∧
        ∀ σ : State (Occupation (Fin n)),
          GaussianAt σ.coefficients (hetEstimate n δ r).1 (hetEstimate n δ r).2 →
          BosonicLearn.traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ ≤ 1 / 2 →
      ∀ (V : OscillatorCovariance (Fin n)) (m : InterleavedQuadrature (Fin n) → ℝ), IsValidCov V →
      ((4.3 / ε) * (2 * n + (V⁻¹).trace) *
          (Real.sqrt (2 * n) + Real.sqrt (2 * Real.log (2 / δ)))) ^ 2 ≤
        C * n * meanEnergy V m ^ 2 * Real.log (1 / δ) / ε ^ 2) := by sorry

end GaussEITomo
