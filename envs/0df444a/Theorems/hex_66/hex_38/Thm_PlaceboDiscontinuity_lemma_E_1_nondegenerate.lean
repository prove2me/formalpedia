-- Prove2me | Theorems.hex_66.hex_38.Thm_PlaceboDiscontinuity_lemma_E_1_nondegenerate
-- name    : PlaceboDiscontinuity.lemma_E_1_nondegenerate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:04:15.467434+00:00
-- url     : https://prove2.me/theorems/66384849-e53c-5f37-ae91-4eb864b6fbca
-- title:
--   Lemma E.1, case $\kappa\neq0$: $n^{-1}Q_-\to_p\kappa\,\mathrm{Cov}_-(Z,W^\top)$
-- statement:
--   This is Lemma E.1 (p. 54) in the case $\kappa\neq0$, which is the case the source's proof covers.
--
--   **Setting.** $(D_i,Y_i,W_i,Z_i,A_i)$, $i\ge1$, is an i.i.d. sample from the design. Assumptions 7a–c and 8 hold, the conditional means of $Y,W_j,Z_j,Z_jW_k,Z_jY$ given $D=d$ are integrable and uniformly integrable on $\mathcal D(\epsilon)$, and the left limits at the cutoff of the density $f_d$ and of $\mu_{w}$, $\mu_z$, $\mu_{zw^\top}$ exist. The bandwidths satisfy $h_n>0$, $h_n\to0$ and $nh_n\to\infty$. Let $\omega_{i,-}=h_n^{-1}\mathbf 1(D_i<d^*)K(|D_i-d^*|/h_n)$, and let $W_i^\perp$ be the residual of the below-cutoff weighted local linear regression of $W_i$ on $(1,(D_i-d^*)/h_n)$. Put
--
--   $$
--   \frac1n Q_-=\frac1n\sum_{i\le n}\omega_{i,-}\,Z_i\,(W_i^{\perp})^\top ,\qquad \kappa=f_{d,-}(d^*)\int_0^\infty K(u)\,du .
--   $$
--
--   **Claim.** If $\kappa\neq0$, then
--
--   $$
--   \frac1n Q_-\ \xrightarrow{\;p\;}\ \kappa\,\lim_{\epsilon\downarrow0}\operatorname{Cov}\bigl(Z_i,W_i^\top\mid D_i=d^*-\epsilon\bigr).
--   $$
--
--   The hypothesis $\kappa\neq0$ means that $f_{d,-}(d^*)\neq0$ and that the kernel is not a.e. zero on the half-line. This makes the limit $\Gamma_{-,1}$ of the local design matrix invertible, which the source's argument (via Hahn et al. 2001) uses. Together with the degenerate case $\kappa=0$, this gives Lemma E.1.
--
--   **Formalization Note.** Convergence in probability is entrywise and uses outer probabilities. $\kappa\neq0$ is stated as `O.fSide Side.minus * ∫ u in Ioi 0, K u ≠ 0`.
-- source:
--   Rahul Singh and Moses Stewart, Placebo Discontinuity Design, arXiv:2507.12693v2, https://arxiv.org/abs/2507.12693, Lemma E.1 (p. 54); its proof (pp. 54-55) inverts the limit of the local design matrix via Hahn et al. (2001, Section 4.1), which requires f_{d,-}(d*) > 0 and a nondegenerate kernel.

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix

namespace PlaceboDiscontinuity

/-- Lemma E.1 (`Q₋`-limit, p. 54), non-degenerate case `κ = f_{d,−}(d*) ∫_0^∞ K ≠ 0`. Same
hypotheses and conclusion as `lemma_E_1`, plus `κ ≠ 0` (the case covered by the source's argument,
which inverts `Γ_{−,1}` via Hahn et al. 2001). -/
theorem lemma_E_1_nondegenerate {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} (O : Design q) (P : Measure Ω)
    (X : ℕ → Ω → Obs q) (hX : IsIIDSample P X O) (ε : ℝ) (hε : 0 < ε) (g : Side → ℝ → ℝ)
    (γ : Side → Vec q) (h7a : O.Assumption7a ε g) (h7b : O.Assumption7b ε g γ)
    (h7c : O.Assumption7c ε) (K : ℝ → ℝ) (h8 : Assumption8 K) (hn : ℕ → ℝ)
    (hpos : ∀ n, 0 < hn n) (hh0 : Tendsto hn atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * hn n) atTop atTop) (hmi : O.MeansIntegrable ε) (hui : O.DesignUI ε)
    (hlim : HasSideLim Side.minus (fun t => O.fD (O.dstar + t)) ∧
      (∀ j, HasSideLim Side.minus (O.muW j)) ∧ (∀ j, HasSideLim Side.minus (O.muZ j)) ∧
      ∀ j k, HasSideLim Side.minus (O.muZW j k))
    (hκ : O.fSide Side.minus * ∫ u in Ioi (0 : ℝ), K u ≠ 0) :
    ConvInProbMat P (fun n ω => (⟨K, O.dstar, hn n, hn n⟩ : Tuning).QminusAvg (path X ω) n)
      ((O.fSide Side.minus * ∫ u in Ioi (0 : ℝ), K u) • O.covZW Side.minus) := by sorry

end PlaceboDiscontinuity
