-- Prove2me | Theorems.hex_be.hex_97.Thm_GaussEITomo_theorem_17
-- name    : GaussEITomo.theorem_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:58:47.828664+00:00
-- url     : https://prove2.me/theorems/be974917-0abc-5a72-a73a-1d6133e68643
-- title:
--   Theorem 17 — tomography with access to $\rho^{\mathsf T}$: $\frac12\|\rho(\hat V,\hat m)-\rho(V,m)\|_1\le8.7n\chi/\sqrt N$ w.p. $\ge1-\delta$, and $N=O(\frac{n^3}{\varepsilon^2}\log\delta^{-1})$
-- statement:
--   Let $\rho=\rho(V,m)$ be an unknown $n$-mode Gaussian state ($n\ge1$) and let $\hat r_1,\dots,\hat r_N$ be i.i.d. outcomes of the Lemma 16 scheme on $\rho\otimes\rho^{\mathsf T}$. Let $\hat m=\hat\mu_h/2$, $\hat V=\hat\Sigma_h/(1-\zeta)$, $\zeta=2\chi/\sqrt N+2\chi^2/N$, $\chi=\sqrt{2n}+\sqrt{2\log(2/\delta)}$, $\delta\in(0,1)$, $N\ge1$.
--
--   1. (S148) If $\zeta<1$: with probability at least $1-\delta$, $\hat V$ is a valid covariance matrix and $\frac12\|\rho(\hat V,\hat m)-\rho(V,m)\|_1\le8.7\,n\chi/\sqrt N$.
--   2. There is an absolute $C>0$ such that for all $n\ge1$, $\varepsilon\in(0,1)$ and $\delta\in(0,1/2]$, every $N\ge C\frac{n^3}{\varepsilon^2}\log(1/\delta)$ gives, with probability at least $1-\delta$, a valid $\hat V$ with $\frac12\|\rho(\hat V,\hat m)-\rho(V,m)\|_1\le\varepsilon$.
--
--   Differences from the source:
--   - encoding: samples of the generalized heterodyne measurement on $\rho\otimes\rho^{\mathsf T}$ (Lemma 16) → i.i.d. samples of the law of $\sqrt2(x_1,p_2)$, $(x_1,p_2)$ the homodyne law of $U_B(\rho\otimes\rho^{\mathsf T})U_B^\dagger$ (`IsGaussianUnitaryImage`, `IsHomodyneXPLaw`); reason: the scheme of Lemma 16 with the conventions of Lemma 5
--   - encoding: (S148) for every $N$ → (S148) under $\zeta<1$; reason: $\hat V=\hat\Sigma_h/(1-\zeta)$ is undefined at $\zeta=1$ and not a valid estimate for $\zeta>1$; there $8.7n\chi/\sqrt N>1$, so only undefined cases are excluded
--   - encoding: the Gaussian state $\rho(\hat V,\hat m)$ → every density operator with characteristic-function moments $(\hat m,\hat V)$ (`GaussianAt`); the event also contains validity of $\hat V$; reason: $\rho(\hat V,\hat m)$ exists and is unique exactly when $\hat V$ is a valid covariance matrix (p. 13); the paper's "valid estimate"
--   - encoding: "with probability at least $1-\delta$, P holds" → a measurable event of probability at least $1-\delta$ on which P holds (`WithProbAtLeast`); reason: the inner-measure form; it never uses the outer measure of a non-measurable set
--   - reading: $N=O\big(\frac{n^3}{\varepsilon^2}\log\delta^{-1}\big)$ suffices → an absolute $C$ with $N\ge C\frac{n^3}{\varepsilon^2}\log(1/\delta)$ sufficient for $\delta\in(0,1/2]$; reason: $\log\delta^{-1}\to0$ as $\delta\to1$ while $(8.7n\chi/\varepsilon)^2$ does not, so the O is uniform only for $\delta$ bounded away from 1
--   - reading: homodyne of $\hat x$ on "one output arm" and $\hat p$ on "the other" → $\hat x$ on arm 1 (the arm of $\rho$ in the beam-splitter input) and $\hat p$ on arm 2, as in Lemma 5; reason: Lemma 5 fixes this assignment and Lemma 16, Proposition 15 and Sec. IV.B apply Lemma 5
-- source:
--   Bittel, Mele, Eisert, Mele, Energy-independent tomography of Gaussian states, arXiv:2508.14979v2, Theorem 17, p. 32, Eqs. (S147)-(S148)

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
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance oscillatorTensor)

namespace GaussEITomo

/-- **Theorem 17 (energy-independent Gaussian state tomography with access to the transposed
state).** arXiv:2508.14979v2, Theorem 17, p. 32, Eqs. (S147)-(S148).

Let `ρ = ρ(V, m)` be an `n`-mode Gaussian state, and let `r̂₁, …, r̂_N` be i.i.d. outcomes of the
Lemma 16 scheme on `ρ ⊗ ρᵀ` (beam splitter `τ = U_B (ρ ⊗ ρᵀ) U_B†`, homodyne law `μ`,
`r = √2(x₁, p₂)`). Let `m̂ = µ̂_h/2`, `V̂ = Σ̂_h/(1 − ζ)`, `ζ = 2χ/√N + 2χ²/N`,
`χ = √(2n) + √(2 log(2/δ))`.
1. (S148) With probability at least `1 − δ`, `V̂` is valid and `½‖ρ(V̂, m̂) − ρ(V, m)‖₁ ≤ 8.7 n χ/√N`.
2. There is an absolute `C > 0` such that for all `n ≥ 1`, `ε ∈ (0, 1)`, `δ ∈ (0, 1/2]`, every
   `N ≥ C (n³/ε²) log(1/δ)` gives `½‖ρ(V̂, m̂) − ρ(V, m)‖₁ ≤ ε` (with `V̂` valid) with probability
   at least `1 − δ`.

**Formalization Note.** `ρ(V̂, m̂)` is any density operator with these moments; the event contains
validity of `V̂`. Clause 1 assumes `ζ < 1`, where `V̂` is defined (for `ζ ≥ 1`,
`8.7nχ/√N > 1`). The printed `N = O((n³/ε²) log δ⁻¹)` is taken for `δ ≤ 1/2`, where
`log(2/δ) ≤ 2 log(1/δ)` (as `δ → 1` the printed `log δ⁻¹ → 0`). -/
theorem theorem_17 :
    (∀ (n : ℕ), 1 ≤ n → ∀ (ρ : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ)
      (V : OscillatorCovariance (Fin n)), GaussianAt ρ.coefficients m V →
      ∀ (τ : State (Occupation (Fin n ⊕ Fin n))),
      IsGaussianUnitaryImage (beamSplitter n)
        (oscillatorTensor ρ.coefficients (fockTranspose ρ.coefficients)) τ.coefficients →
      ∀ (μ : Measure (InterleavedQuadrature (Fin n) → ℝ)), IsHomodyneXPLaw τ.coefficients μ →
      ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ (N : ℕ), 1 ≤ N → zeta (chi (2 * n) δ) N < 1 →
      WithProbAtLeast (Measure.pi fun _ : Fin N => μ.map (fun y => Real.sqrt 2 • y)) (1 - δ)
        (fun r =>
          IsValidCov (transposeEstimate n δ r).2 ∧
          ∀ σ : State (Occupation (Fin n)),
            GaussianAt σ.coefficients (transposeEstimate n δ r).1 (transposeEstimate n δ r).2 →
            BosonicLearn.traceDist σ.coefficients ρ.coefficients ≤
              ENNReal.ofReal (8.7 * n * chi (2 * n) δ / Real.sqrt N))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ ≤ 1 / 2 →
      ∀ (ρ : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ)
      (V : OscillatorCovariance (Fin n)), GaussianAt ρ.coefficients m V →
      ∀ (τ : State (Occupation (Fin n ⊕ Fin n))),
      IsGaussianUnitaryImage (beamSplitter n)
        (oscillatorTensor ρ.coefficients (fockTranspose ρ.coefficients)) τ.coefficients →
      ∀ (μ : Measure (InterleavedQuadrature (Fin n) → ℝ)), IsHomodyneXPLaw τ.coefficients μ →
      ∀ (N : ℕ), C * n ^ 3 / ε ^ 2 * Real.log (1 / δ) ≤ N →
      WithProbAtLeast (Measure.pi fun _ : Fin N => μ.map (fun y => Real.sqrt 2 • y)) (1 - δ)
        (fun r =>
          IsValidCov (transposeEstimate n δ r).2 ∧
          ∀ σ : State (Occupation (Fin n)),
            GaussianAt σ.coefficients (transposeEstimate n δ r).1 (transposeEstimate n δ r).2 →
            BosonicLearn.traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε)) := by sorry

end GaussEITomo
