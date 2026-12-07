-- Prove2me | Theorems.hex_d3.hex_7c.Thm_LossyGBS_eq_S37
-- name    : LossyGBS.eq_S37
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:52.592505+00:00
-- url     : https://prove2.me/theorems/d37c5df7-8a89-5d67-b6a6-ea8ccefee357
-- title:
--   Eq. (S37) — local obstruction: no positive mixture of centered Gaussians with mean covariance $\Sigma+\Delta$ is closer than $\tfrac12e^{-b}(e^{-a}-1+a)$
-- statement:
--   Let $\rho$ be a centered Gaussian state of $M$ modes with covariance $\Sigma=I/2+K$, let $i$ be an output with $\lambda_i>0$, and let $\Delta=\Delta_i$. Let $\sigma=\sum_jp_j\rho_{\Sigma_j}$ be a positive mixture ($p_j\ge0$, $\sum_jp_j=1$, countably many terms) of centered Gaussian states $\rho_{\Sigma_j}$ whose covariances average to $\sum_jp_j\Sigma_j=\Sigma+\Delta$. For every $z\in\mathbb R^{2M}$, put $a=z^T\Delta z/2$ and $b=z^T\Sigma z/2$. Then:
--
--   1. the exact conditional characteristic function is $\chi_{\rho_i^-}(z)=\big(1-\tfrac12z^T\Delta z\big)e^{-z^T\Sigma z/2}$;
--   2. by convexity, $\chi_\sigma(z)\ge e^{-a-b}$;
--   3. since the Weyl operator is unitary, $D_{\rm tr}(\rho_i^-,\sigma)\ge\tfrac12|\chi_{\rho_i^-}(z)-\chi_\sigma(z)|$;
--   4. $\tfrac12|\chi_{\rho_i^-}(z)-\chi_\sigma(z)|\ge\tfrac12e^{-b}(e^{-a}-1+a)$.
--
--   The lower bound is of second order in $\Delta$ and concerns one conditional state. It shows that the second-order local error of the centered reset is not an artefact of the Gaussian choice.
--
--   Differences from the source:
--   - encoding: characteristic function χ_ρ(z), e^{−zᵀΣz/2} for a centered Gaussian with covariance Σ; D_tr = ½‖·‖₁ → chi = published Support50.P14.oscillatorCharacteristic (Tr ρ e^{iz·R}) re-indexed to grouped quadratures; BosonicLearn.traceDist = ½ × nuclear norm (Dependency50.P33.traceSize); reason: same convention as SM p. 6 (vacuum I/2); the nuclear norm is the trace norm on trace-class operators
--   - reading: a positive mixture of centered Gaussians σ = ∑_j p_j ρ_{Σ_j} with ∑_j p_j Σ_j = Σ + ∆ → countable mixture: p_j ≥ 0 with HasSum p 1, each ρ_j a centered Gaussian State with covariance Σ_j, HasSum (p_j Σ_j) (Σ + ∆), σ the entrywise sum ∑ p_j ρ_j; reason: covers finite mixtures (p_j = 0 beyond a point) and every countable one whose covariances average
-- source:
--   Youngrong Lim, Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root Regime, arXiv:2610.06526v1, Eq. (S37), SM p. 6 (PDF 12), Sec. SIII C

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_ef.hex_4b.Def_LossyGBS_Setup
import Definitions.hex_ce.hex_e1.Def_LossyGBS_Sampler
import Definitions.hex_31.hex_d6.Def_LossyGBS_Reset
import Definitions.hex_28.hex_9d.Def_LossyGBS_Pair
open scoped ENNReal Matrix
open MeasureTheory Filter Topology Asymptotics
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace LossyGBS

/-- **Eq. (S37)** (local obstruction for centered Gaussian mixtures; arXiv:2610.06526v1, SM p. 6,
PDF 12).  Let `ρ` be a centered Gaussian state with covariance `Σ = I/2 + K`, `i` an output with
`λ_i > 0`, `∆ = ∆_i`, and let `σ = ∑_j p_j ρ_{Σ_j}` be a (countable) positive mixture of centered
Gaussian states with `∑_j p_j Σ_j = Σ + ∆`.  For every `z ∈ ℝ^{2M}`, with `a = zᵀ∆z/2`,
`b = zᵀΣz/2`:
`χ_{ρ_i^−}(z) = (1 − ½zᵀ∆z) e^{−zᵀΣz/2}`, `χ_σ(z) ≥ e^{−a−b}` (convexity), and
`D_tr(ρ_i^−, σ) ≥ ½|χ_{ρ_i^−}(z) − χ_σ(z)| ≥ ½e^{−b}(e^{−a} − 1 + a)`. -/
theorem eq_S37 (M : ℕ) (S : Cov M) (ρ : State (Occupation (Fin M)))
    (hρ : BosonicLearn.IsGaussianState ρ 0 S) (i : Fin M) (hi : 0 < rate (S - vacCov M) i)
    (p : ℕ → ℝ) (Sj : ℕ → Cov M) (ρj : ℕ → State (Occupation (Fin M)))
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1)
    (hρj : ∀ j, BosonicLearn.IsGaussianState (ρj j) 0 (Sj j))
    (hmean : HasSum (fun j => p j • Sj j) (S + jump (S - vacCov M) i))
    (σ : Matrix (Occupation (Fin M)) (Occupation (Fin M)) ℂ)
    (hσ : ∀ m n, HasSum (fun j => (p j : ℂ) * (ρj j).coefficients m n) (σ m n))
    (z : Quad M → ℝ) :
    let ρm := subtracted ρ.coefficients (S - vacCov M) i
    let a := quadForm (jump (S - vacCov M) i) z / 2
    let b := quadForm S z / 2
    chi ρm z = ((1 - quadForm (jump (S - vacCov M) i) z / 2) * Real.exp (-(quadForm S z / 2)) : ℝ) ∧
    Real.exp (-a - b) ≤ (chi σ z).re ∧
    ENNReal.ofReal (‖chi ρm z - chi σ z‖ / 2) ≤ BosonicLearn.traceDist ρm σ ∧
    Real.exp (-b) * (Real.exp (-a) - 1 + a) / 2 ≤ ‖chi ρm z - chi σ z‖ / 2 := by sorry

end LossyGBS
