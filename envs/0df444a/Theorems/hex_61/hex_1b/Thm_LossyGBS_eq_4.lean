-- Prove2me | Theorems.hex_61.hex_1b.Thm_LossyGBS_eq_4
-- name    : LossyGBS.eq_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:10.312548+00:00
-- url     : https://prove2.me/theorems/611be412-fc22-5965-8b7f-6f4b8b7913e7
-- title:
--   Eq. (4) — classical two-mode count constraint $q_{11}-q_{20}-q_{02}\le 0$
-- statement:
--   Let $q_{jk}$ denote the probability that two output modes record $j$ and $k$ photons.
--
--   1. For a product coherent state whose two modes have intensities $I,J\ge0$, the counts are independent Poisson variables, and
--   $$q_{11}-q_{20}-q_{02}=-\tfrac12e^{-I-J}(I-J)^2\le0 .$$
--   2. Every P-classical state inherits the constraint by mixing. For every Borel probability measure $\mu$ on $\mathbb C^M$ and any two distinct outputs $i\neq k$, the two-mode marginal of $Q_\sigma$, $\sigma=\int\mu(d\alpha)|\alpha\rangle\langle\alpha|$, satisfies
--   $$q_{11}-q_{20}-q_{02}\le0 .$$
--
--   This is the constraint on classical count probabilities that the lossy squeezed pair violates, Eq. (5). It is the first ingredient of the lower bound in Theorem 1.
--
--   Differences from the source:
--   - encoding: σ = ∫µ(dα)|α⟩⟨α| ∈ C_M and its PNR distribution Q_σ → classicalLaw µ n = ∫ ∏ᵢ e^{−|αᵢ|²}|αᵢ|^{2nᵢ}/nᵢ! dµ(α) for a Borel probability measure µ on ℂ^M; reason: Q_σ depends on σ only through µ, as stated after Eq. (2); every µ is allowed
--   - reading: a constraint on the counts of the two outputs of one pair; every σ ∈ C_M inherits it → the inequality for the marginal of Q_σ on any two distinct outputs i ≠ k, for every Borel probability measure µ; reason: the mixing argument does not use which two outputs are taken
-- source:
--   Youngrong Lim, Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root Regime, arXiv:2610.06526v1, Eq. (4), p. 2; SM p. 1 (PDF 7), Sec. SI A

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

/-- **Eq. (4)** (arXiv:2610.06526v1, p. 2; SM p. 1, PDF 7).
1. For a product coherent state with intensities `I, J ≥ 0` the two counts are independent Poisson
   variables and `q₁₁ − q₂₀ − q₀₂ = −½ e^{−I−J}(I − J)² (≤ 0)`.
2. Every P-classical state inherits the constraint by mixing: for every Borel probability measure
   `µ` on `ℂ^M` and any two distinct outputs `i ≠ k`, the two-mode marginal of `Q_σ` satisfies
   `q₁₁ − q₂₀ − q₀₂ ≤ 0`. -/
theorem eq_4 :
    (∀ I J : ℝ, 0 ≤ I → 0 ≤ J →
      poissonWeight I 1 * poissonWeight J 1 - poissonWeight I 2 * poissonWeight J 0 -
          poissonWeight I 0 * poissonWeight J 2 =
        -(1 / 2) * Real.exp (-I - J) * (I - J) ^ 2) ∧
    ∀ (M : ℕ) (μ : Measure (Fin M → ℂ)), IsProbabilityMeasure μ → ∀ i k : Fin M, i ≠ k →
      twoModeMarginal (classicalLaw μ) i k 1 1 - twoModeMarginal (classicalLaw μ) i k 2 0 -
          twoModeMarginal (classicalLaw μ) i k 0 2 ≤ 0 := by sorry

end LossyGBS
