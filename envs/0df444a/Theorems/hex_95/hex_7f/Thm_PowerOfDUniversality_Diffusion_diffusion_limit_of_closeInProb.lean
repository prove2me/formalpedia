-- Prove2me | Theorems.hex_95.hex_7f.Thm_PowerOfDUniversality_Diffusion_diffusion_limit_of_closeInProb
-- name    : PowerOfDUniversality.Diffusion.diffusion_limit_of_closeInProb
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T08:54:20.428899+00:00
-- url     : https://prove2.me/theorems/957f3142-65dd-5bb3-a560-93f10a9deec5
-- title:
--   Converging together: processes close in probability to $\bar Q^N$ share its diffusion limit (2.4)
-- statement:
--   For each $N$ let $X^N$ and $Y^N$ be two $\ell_1$-valued processes on a common probability space $(\Omega_N,\mathbb P_N)$. Assume:
--
--   1. $X^N\Rightarrow\bar Q$ in $D_{\ell_1}[0,\infty)$, where $\bar Q$ is the diffusion limit of Theorem 2.4: $(\bar Q_1,\dots,\bar Q_k)$ solves the integral equations (2.4) with regulator $U_1$, driven by a standard Brownian motion $W$ from an initial value with law $\nu$ independent of $W$, and $\bar Q_i\equiv0$ for $i\ge k+1$;
--   2. for every $t\ge0$ and $\varepsilon>0$,
--   $$\mathbb P_N\Bigl(\sup_{s\in[0,t]}\|X^N(s)-Y^N(s)\|_1\ge\varepsilon\Bigr)\longrightarrow0 ;$$
--   3. for all large $N$, $\mathbb P_N$ is a probability measure, $Y^N$ is measurable as a path-valued random element, and almost surely its path is $\ell_1$-càdlàg.
--
--   Then $Y^N\Rightarrow\bar Q$ in $D_{\ell_1}[0,\infty)$ as well; that is, $Y^N$ has the diffusion limit (2.4).
--
--   This is the converging-together principle (Billingsley, Theorem 3.1) for the limit (2.4), in the coupling form in which weak convergence is stated throughout this mission. It is the last step of the proof of Proposition 5.1: once JSQ$(d(N))$ is shown to differ negligibly on the diffusion scale from the S-coupled JSQ system, which has the limit (2.4), JSQ$(d(N))$ has the same limit.
--
--   **Formalization Note** Weak convergence is `CouplingConvergesL1` (a common probability space carrying copies with the right laws that converge almost surely uniformly on compacts in $\ell_1$). The limit of (2.4) has continuous paths, which is what makes the coupling form equivalent to $J_1$ weak convergence here.
-- source:
--   P. Billingsley, Convergence of Probability Measures, 2nd ed., Wiley 1999, Theorem 3.1; used in Mukherjee, Borst, van Leeuwaarden & Whiting, arXiv:1612.00723v2, p. 32, proof of Proposition 5.1 ('the JSQ(d(N)) scheme and the JSQ(n(N),d(N)) scheme have the same diffusion limit')

import Mathlib
import Definitions.hex_3d.hex_50.Def_PowerOfDUniversality_Diffusion_Schemes
import Definitions.hex_bc.hex_d1.Def_PowerOfDUniversality_Diffusion_HalfinWhitt

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **Converging together to the diffusion limit** (Billingsley, *Convergence of Probability
Measures*, 2nd ed., Theorem 3.1, in the coupling form of weak convergence; the step "the two
schemes have the same diffusion limit" in the proof of Proposition 5.1 of Mukherjee, Borst,
van Leeuwaarden & Whiting, arXiv:1612.00723v2, p. 32). If the processes `X N` converge weakly in
`D_{ℓ¹}[0, ∞)` to the diffusion limit (2.4) (`HasDiffusionLimit24`), and processes `Y N` on the same
probability spaces, measurable and almost surely `ℓ¹`-càdlàg, are close to `X N` in probability
uniformly on compacts, then the `Y N` converge to the same diffusion limit. -/
theorem diffusion_limit_of_closeInProb (β : ℝ) (k : ℕ) (ν : Measure (Fin k → ℝ))
    {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (X Y : ∀ N, Ω N → ℝ → ℕ → ℝ)
    (hX : HasDiffusionLimit24 β k ν P X) (hXY : CloseInProb P X Y)
    (hP : ∀ᶠ N in atTop, IsProbabilityMeasure (P N))
    (hYm : ∀ᶠ N in atTop, AEMeasurable (fun ω (t : ℝ≥0) => Y N ω t) (P N))
    (hYc : ∀ᶠ N in atTop, ∀ᵐ ω ∂(P N), IsCadlagL1 (Y N ω)) :
    HasDiffusionLimit24 β k ν P Y := by sorry

end PowerOfDUniversality.Diffusion
