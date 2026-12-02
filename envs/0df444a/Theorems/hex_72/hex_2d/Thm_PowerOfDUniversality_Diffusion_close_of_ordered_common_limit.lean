-- Prove2me | Theorems.hex_72.hex_2d.Thm_PowerOfDUniversality_Diffusion_close_of_ordered_common_limit
-- name    : PowerOfDUniversality.Diffusion.close_of_ordered_common_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:50:11.558723+00:00
-- url     : https://prove2.me/theorems/722dd078-3dd2-51f2-87bc-7d0ce95c1691
-- title:
--   Tail-ordered processes with a common diffusion limit are close in probability
-- statement:
--   Let $X^N$ and $Y^N$, $N\ge1$, be processes with values in $\ell^1$ (sequences indexed by levels $i\ge0$) on common probability spaces $(\Omega_N,\mathbb P_N)$, and write their tails as
--
--   $$
--   T_m(x)=\sum_{i\ge m}x_i,\qquad m\ge0 .
--   $$
--
--   Assume:
--
--   1. the interleaved sequence $X^0,Y^0,X^1,Y^1,\dots$ converges weakly in $D_{\ell^1}[0,\infty)$ to the diffusion limit (2.4) with parameter $\beta$, level $k$ and initial law $\nu$, so that $X^N$ and $Y^N$ have the same diffusion limit;
--   2. the tails are ordered on finite horizons with probability tending to one: for every $t\ge0$,
--   $$\mathbb P_N\bigl(T_m(X^N(s))<T_m(Y^N(s))\ \text{for some } s\in[0,t],\ m\ge0\bigr)\to0;$$
--   3. eventually in $N$, each $\mathbb P_N$ is a probability measure, and $X^N$, $Y^N$ are measurable random paths whose paths are almost surely $\ell^1$-càdlàg and summable at every time.
--
--   Then $X^N$ and $Y^N$ are asymptotically indistinguishable: for every $t\ge0$ and $\varepsilon>0$,
--
--   $$
--   \mathbb P_N\Bigl(\sup_{s\in[0,t]}\|X^N(s)-Y^N(s)\|_1\ge\varepsilon\Bigr)\to0 .
--   $$
--
--   This turns the stochastic ordering of Proposition 3.1 together with Claim (i) ("MJSQ$(n(N))$ has the same diffusion limit as JSQ") into the pathwise closeness used to control the sandwich of Corollary 3.3 in the proof of Proposition 5.1.
--
--   **Formalization Note** Weak convergence is in the coupling form `HasDiffusionLimit24`; the interleaved sequence lives on $(\Omega_{\lfloor j/2\rfloor},\mathbb P_{\lfloor j/2\rfloor})$. Tails are written as $\sum_i \mathbf 1[m\le i]\,(X_i-Y_i)$.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, p. 32, proof of Proposition 5.1, Claims (i)-(ii) (MJSQ(n(N)) and JSQ have the same diffusion limit; Corollary 3.3 bounds), Proposition 3.1 (p. 12, stochastic ordering)

import Mathlib
import Definitions.hex_bc.hex_d1.Def_PowerOfDUniversality_Diffusion_HalfinWhitt
import Definitions.hex_2d.hex_89.Def_PowerOfDUniversality_Diffusion_Loss

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **Ordered processes with the same diffusion limit are asymptotically indistinguishable**
(the step from "MJSQ(n(N)) has the same diffusion limit as JSQ" plus the stochastic ordering of
Proposition 3.1 to closeness, proof of Proposition 5.1, arXiv:1612.00723v2, p. 32). If the
interleaved sequence `X 0, Y 0, X 1, Y 1, …` converges to the diffusion limit (2.4) (so both
sequences have the same limit), the tails of `X` dominate those of `Y` on `[0, t]` with
probability tending to one, and the paths are measurable, a.s. summable and `ℓ¹`-càdlàg, then
`sup_{s ≤ t} ‖X N (s) − Y N (s)‖₁ → 0` in probability. -/
theorem close_of_ordered_common_limit (β : ℝ) (k : ℕ) (ν : Measure (Fin k → ℝ))
    {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (X Y : ∀ N, Ω N → ℝ → ℕ → ℝ)
    (hlim : HasDiffusionLimit24 (Ω := fun j => Ω (j / 2)) β k ν (fun j => P (j / 2))
      (fun j ω => if j % 2 = 0 then X (j / 2) ω else Y (j / 2) ω))
    (hP : ∀ᶠ N in atTop, IsProbabilityMeasure (P N))
    (hXm : ∀ᶠ N in atTop, AEMeasurable (fun ω (t : ℝ≥0) => X N ω t) (P N))
    (hYm : ∀ᶠ N in atTop, AEMeasurable (fun ω (t : ℝ≥0) => Y N ω t) (P N))
    (hXc : ∀ᶠ N in atTop, ∀ᵐ ω ∂(P N), IsCadlagL1 (X N ω))
    (hYc : ∀ᶠ N in atTop, ∀ᵐ ω ∂(P N), IsCadlagL1 (Y N ω))
    (hsum : ∀ᶠ N in atTop, ∀ᵐ ω ∂(P N), ∀ s : ℝ, Summable (X N ω s) ∧ Summable (Y N ω s))
    (hord : ∀ t : ℝ, 0 ≤ t → Tendsto (fun N => P N {ω | ∃ s ∈ Set.Icc 0 t, ∃ m : ℕ,
      ∑' i, (if m ≤ i then X N ω s i - Y N ω s i else 0) < 0}) atTop (𝓝 0)) :
    CloseInProb P X Y := by
  sorry

end PowerOfDUniversality.Diffusion
