-- Prove2me | Theorems.hex_a9.hex_ff.Thm_PlaceboDiscontinuity_lemma_E_1_degenerate
-- name    : PlaceboDiscontinuity.lemma_E_1_degenerate
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-19T02:04:13.486619+00:00
-- url     : https://prove2.me/theorems/a9ff9f28-7717-5f3e-9bae-15a24c4efe1a
-- title:
--   Lemma E.1, case $\kappa=0$: $n^{-1}Q_-\to_p0$
-- statement:
--   This is Lemma E.1 (p. 54) in the degenerate case $\kappa=0$, which the source's proof does not cover.
--
--   **Setting.** The setting is that of Lemma E.1. $(D_i,Y_i,W_i,Z_i,A_i)$, $i\ge1$, is an i.i.d. sample from the design. Assumptions 7a–c and 8 hold, the conditional means of $Y,W_j,Z_j,Z_jW_k,Z_jY$ given $D=d$ are integrable and uniformly integrable on $\mathcal D(\epsilon)$, and the left limits at the cutoff of $f_d$, $\mu_w$, $\mu_z$, $\mu_{zw^\top}$ exist. The bandwidths satisfy $h_n>0$, $h_n\to0$ and $nh_n\to\infty$. With the below-cutoff weights $\omega_{i,-}=h_n^{-1}\mathbf 1(D_i<d^*)K(|D_i-d^*|/h_n)$ and the local-linear residuals $W_i^\perp$, put
--
--   $$
--   \frac1n Q_-=\frac1n\sum_{i\le n}\omega_{i,-}\,Z_i\,(W_i^{\perp})^\top ,\qquad \kappa=f_{d,-}(d^*)\int_0^\infty K(u)\,du .
--   $$
--
--   **Claim.** If $\kappa=0$, then
--
--   $$
--   \frac1n Q_-\ \xrightarrow{\;p\;}\ \kappa\,\lim_{\epsilon\downarrow0}\operatorname{Cov}\bigl(Z_i,W_i^\top\mid D_i=d^*-\epsilon\bigr)=0 .
--   $$
--
--   The case $\kappa=0$ occurs when the kernel vanishes almost everywhere, or when the density of $D$ tends to $0$ at the cutoff from the left. Assumption 7c only requires $f_d$ to be nonzero on the punctured neighbourhood $\mathcal D(\epsilon)\setminus\{d^*\}$. In this case the local design matrix $\hat\Gamma_{-,1}$ tends to the singular matrix $\Gamma_{-,1}$, so the continuous-mapping argument of the source does not apply. Together with the case $\kappa\neq0$, this gives Lemma E.1.
--
--   **Formalization Note.** $\kappa=0$ is stated as `O.fSide Side.minus * ∫ u in Ioi 0, K u = 0`. The conclusion is literally that of `lemma_E_1`.
-- source:
--   Rahul Singh and Moses Stewart, Placebo Discontinuity Design, arXiv:2507.12693v2, https://arxiv.org/abs/2507.12693, Lemma E.1 (p. 54); its proof (pp. 54-55) inverts the limit of the local design matrix via Hahn et al. (2001, Section 4.1), which requires f_{d,-}(d*) > 0 and a nondegenerate kernel.

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix

namespace PlaceboDiscontinuity

/-- Lemma E.1 (`Q₋`-limit, p. 54), degenerate case `κ = f_{d,−}(d*) ∫_0^∞ K = 0`. Same
hypotheses and conclusion as `lemma_E_1`, plus `κ = 0` (so the claimed limit is `0`). -/
theorem lemma_E_1_degenerate {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} (O : Design q) (P : Measure Ω)
    (X : ℕ → Ω → Obs q) (hX : IsIIDSample P X O) (ε : ℝ) (hε : 0 < ε) (g : Side → ℝ → ℝ)
    (γ : Side → Vec q) (h7a : O.Assumption7a ε g) (h7b : O.Assumption7b ε g γ)
    (h7c : O.Assumption7c ε) (K : ℝ → ℝ) (h8 : Assumption8 K) (hn : ℕ → ℝ)
    (hpos : ∀ n, 0 < hn n) (hh0 : Tendsto hn atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * hn n) atTop atTop) (hmi : O.MeansIntegrable ε) (hui : O.DesignUI ε)
    (hlim : HasSideLim Side.minus (fun t => O.fD (O.dstar + t)) ∧
      (∀ j, HasSideLim Side.minus (O.muW j)) ∧ (∀ j, HasSideLim Side.minus (O.muZ j)) ∧
      ∀ j k, HasSideLim Side.minus (O.muZW j k))
    (hκ : O.fSide Side.minus * ∫ u in Ioi (0 : ℝ), K u = 0) :
    ConvInProbMat P (fun n ω => (⟨K, O.dstar, hn n, hn n⟩ : Tuning).QminusAvg (path X ω) n)
      ((O.fSide Side.minus * ∫ u in Ioi (0 : ℝ), K u) • O.covZW Side.minus) := by sorry

end PlaceboDiscontinuity
