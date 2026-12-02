-- Prove2me | Theorems.hex_b5.hex_89.Thm_PowerOfDUniversality_Diffusion_diffusion_limit_affine
-- name    : PowerOfDUniversality.Diffusion.diffusion_limit_affine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:13:24.797269+00:00
-- url     : https://prove2.me/theorems/b589d941-d877-5f73-a101-a01020081280
-- title:
--   Diffusion limit (2.4) is invariant under asymptotically trivial affine rescaling
-- statement:
--   Let $X^{(j)}$ be $\ell_1$-valued processes, each on its own probability space, that converge weakly in $D_{\ell_1}[0,\infty)$ to the diffusion limit (2.4) of Theorem 2.4. Let $c_j\in\mathbb R$ and $r_j\in\ell_1$ be deterministic with
--   $$c_j\to1,\qquad \|r_j\|_1=\sum_i|r_{j,i}|\to0 .$$
--   If for all large $j$ the processes $Y^{(j)}$ satisfy
--   $$Y^{(j)}_i(t)=c_j\,X^{(j)}_i(t)+r_{j,i}\qquad\text{for all outcomes, times }t\text{ and levels }i,$$
--   then $Y^{(j)}$ converge to the same diffusion limit (2.4), with the same $\beta$ and initial law $\nu$.
--
--   In Claim (i) of the proof of Proposition 5.1, MJSQ$(n(N))$ with $N$ servers behaves like JSQ with $\bar N=N-n(N)$ servers. Theorem 2.4 for the latter describes the occupancy scaled with $\bar N$:
--   $$\bigl(-\tfrac{\bar N-Q_1}{\sqrt{\bar N}},\tfrac{Q_2}{\sqrt{\bar N}},\dots\bigr).$$
--   The statement about MJSQ needs the scaling with $N$. The two are related by
--   $$-\tfrac{N-Q_1}{\sqrt N}=\tfrac{\sqrt{\bar N}}{\sqrt N}\Bigl(-\tfrac{\bar N-Q_1}{\sqrt{\bar N}}\Bigr)-\tfrac{n}{\sqrt N},\qquad \tfrac{Q_i}{\sqrt N}=\tfrac{\sqrt{\bar N}}{\sqrt N}\,\tfrac{Q_i}{\sqrt{\bar N}} .$$
--   This is the affine map above with $c=\sqrt{\bar N/N}\to1$ and $\|r\|_1=n/\sqrt N\to0$.
--
--   **Formalization Note** Weak convergence to (2.4) is `HasDiffusionLimit24`, which is stated in coupling form. The $\ell_1$ norm is computed in $[0,\infty]$.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, p. 32, proof of Proposition 5.1, Claim (i) (rescaling between N-n(N) and N servers; Theorem 2.4, p. 7)

import Mathlib
import Definitions.hex_bc.hex_d1.Def_PowerOfDUniversality_Diffusion_HalfinWhitt

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **Rescaling from `N − n` to `N` servers does not change the diffusion limit** (Mukherjee, Borst,
van Leeuwaarden & Whiting, arXiv:1612.00723v2, p. 32, proof of Proposition 5.1, Claim (i): the
diffusion limit of MJSQ(n(N)), viewed as JSQ with `N̄ = N − n(N)` servers, "is the same as that of
the ordinary JSQ policy"). If processes `X j` converge to the diffusion limit (2.4) and, for all
large `j`, `Y j = c_j X j + r_j` coordinatewise at all times, with deterministic `c_j → 1` and
summable `r_j` with `‖r_j‖₁ → 0`, then the `Y j` converge to the same diffusion limit. -/
theorem diffusion_limit_affine (β : ℝ) (k : ℕ) (ν : Measure (Fin k → ℝ)) {Ω : ℕ → Type}
    [∀ j, MeasurableSpace (Ω j)] (P : ∀ j, Measure (Ω j)) (X Y : ∀ j, Ω j → ℝ → ℕ → ℝ)
    (c : ℕ → ℝ) (r : ℕ → ℕ → ℝ) (hX : HasDiffusionLimit24 β k ν P X)
    (hc : Tendsto c atTop (𝓝 1)) (hrs : ∀ j, Summable (r j))
    (hr : Tendsto (fun j => PowerOfDUniversality.Fluid.l1dist (r j) 0) atTop (𝓝 0))
    (hY : ∀ᶠ j in atTop, ∀ ω t i, Y j ω t i = c j * X j ω t i + r j i) :
    HasDiffusionLimit24 β k ν P Y := by sorry

end PowerOfDUniversality.Diffusion
