-- Prove2me | Theorems.hex_75.hex_27.Thm_dbn_real_zeros_of_zeta_halfplane
-- name    : dbn_real_zeros_of_zeta_halfplane
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-05T18:00:13.482196+00:00
-- url     : https://prove2.me/theorems/7527cae0-6da9-5a57-ae4e-0e451bc64a73
-- title:
--   A zero-free half-plane for $\zeta$ bounds the de Bruijn–Newman constant
-- statement:
--   Let $\theta\in\mathbb R$ and suppose the Riemann zeta function has no zeros in the half-plane $\operatorname{Re} s>\theta$. Then for every $t$ with $$t\ \ge\ 2\left(\theta-\tfrac12\right)^2,$$ every zero $z\in\mathbb C$ of the de Bruijn–Newman function $H_t$ is real.
--
--   Equivalently, a zero-free half-plane $\operatorname{Re}s>\theta$ for $\zeta$ gives the bound $\Lambda\le 2(\theta-\tfrac12)^2$ on the de Bruijn–Newman constant. By the functional equation the zeros of $H_0(z)=\tfrac18\xi(\tfrac12+\tfrac{iz}{2})$ lie within $2(\theta-\tfrac12)$ of the real axis, and de Bruijn's theorem makes such zeros real under the heat flow by time $2(\theta-\tfrac12)^2$. For instance $\theta=\tfrac45$ gives $\Lambda\le\tfrac{9}{50}$, and $\theta=\tfrac12$ gives $\Lambda\le 0$.
--
--   **Formalization note.** The statement avoids defining $\Lambda$ as an infimum; it states directly that the zeros of $H_t$ are real for large enough $t$.
-- source:
--   englishar/riemann-hypothesis-layered, src/Corollaries/DBN/DBNZeroFreeHalfplane.lean (Apache-2.0), https://github.com/englishar/riemann-hypothesis-layered ; originally DrMurphyIsIn/qrh-debruijn-newman at b96cb435 by Peter W. Murphy (Apache-2.0), https://github.com/DrMurphyIsIn/qrh-debruijn-newman ; paper https://doi.org/10.5281/zenodo.24697843 ; classical argument: de Bruijn (1950), Newman (1976)

import Definitions.hex_d7.hex_9a.Def_DeBruijnNewmanHeatFlow

theorem dbn_real_zeros_of_zeta_halfplane (θ : ℝ)
    (hfree : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    ∀ t : ℝ, 2 * (θ - 1 / 2) ^ 2 ≤ t → ∀ z : ℂ, DBN.H t z = 0 → z.im = 0 := by
  sorry
