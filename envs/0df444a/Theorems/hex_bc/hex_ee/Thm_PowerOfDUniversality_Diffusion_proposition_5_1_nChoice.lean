-- Prove2me | Theorems.hex_bc.hex_ee.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_nChoice
-- name    : PowerOfDUniversality.Diffusion.proposition_5_1_nChoice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:44:33.272498+00:00
-- url     : https://prove2.me/theorems/bcee56da-e1ec-5752-a00c-14fad3a8718d
-- title:
--   Proof of Proposition 5.1: $n(N)=\lceil N\log N/d(N)\rceil$ has $n/\sqrt N\to0$ and $\sqrt N(1-n/N)^d\to0$
-- statement:
--   Let $d:\mathbb N\to\mathbb N$ satisfy $d(N)/(\sqrt N\log N)\to\infty$, and let
--   $$n(N)=\Bigl\lceil\frac{N\log N}{d(N)}\Bigr\rceil$$
--   be the auxiliary sequence of the proof of Proposition 5.1, rounded up to an integer. Then
--
--   1. $\dfrac{n(N)}{\sqrt N}\to0$, and
--   2. $\sqrt N\Bigl(1-\dfrac{n(N)}{N}\Bigr)^{d(N)}\to0$ as $N\to\infty$.
--
--   The first property places JSQ$(n(N),d(N))$ in a class CJSQ$(n(N))$ with $n(N)=o(\sqrt N)$ (Claims (i)–(ii) of the proof of Proposition 5.1). The second is the hypothesis under which JSQ$(d(N))$ and JSQ$(n(N),d(N))$ are close on the diffusion scale (Claim (iii)). The integer version is needed because $n(N)$ counts ordered servers.
--
--   **Formalization Note** $\lceil\cdot\rceil$ is the natural-number ceiling of a real number; this is the definition `nChoice` of the schemes file.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, p. 32, proof of Proposition 5.1, Claim (iii): choice n(N) = N log(N)/d(N)

import Mathlib
import Definitions.hex_3d.hex_50.Def_PowerOfDUniversality_Diffusion_Schemes

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **The rounded choice `n(N) = ⌈N log N / d(N)⌉`** in the proof of Proposition 5.1
(Mukherjee, Borst, van Leeuwaarden & Whiting, arXiv:1612.00723v2, p. 32). If
`d(N)/(√N log N) → ∞`, then `nChoice d N = ⌈N log N / d(N)⌉` satisfies `n(N)/√N → 0`
(so JSQ(n(N), d(N)) lies in a class CJSQ(n(N)) with `n(N) = o(√N)`) and
`√N (1 − n(N)/N)^{d(N)} → 0` (the hypothesis of Claim (iii)). -/
theorem proposition_5_1_nChoice (d : ℕ → ℕ)
    (hd : Tendsto (fun N : ℕ => (d N : ℝ) / (Real.sqrt N * Real.log N)) atTop atTop) :
    Tendsto (fun N : ℕ => (nChoice d N : ℝ) / Real.sqrt N) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => Real.sqrt N * (1 - (nChoice d N : ℝ) / N) ^ d N) atTop (𝓝 0) := by
  sorry

end PowerOfDUniversality.Diffusion
