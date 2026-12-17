-- Prove2me | Theorems.hex_6a.hex_3a.Thm_DownstreamSwap_uniform
-- name    : DownstreamSwap.uniform
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:42:23.97028+00:00
-- url     : https://prove2.me/theorems/6a3a6fe2-1cb8-5ea1-b233-af03e10d13f8
-- title:
--   A simultaneous bound over all action counts for horizons at least two
-- statement:
--   Let $T\ge2$, $d\ge1$, and let $C$ be a nonempty compact convex subset of the unit cube. A single forecasting strategy on $C$ satisfies the following bound against every adaptive randomized adversary on $C$. For every common Lipschitz bound $L\ge0$ and confidence parameter $\delta>0$, except on an event of outer probability at most $\delta$, the transcript stays in $C$ and simultaneously for all $k\ge1$,
--   $$
--   \mathrm{MDSR}(k)\le 40d(1+L)\sqrt{kT\ln(T/\delta)}.
--   $$
--   The strategy can use the horizon and prediction space. The bound gives an oblivious strategy for the existential form of Theorem 4 after affine normalization.
-- source:
--   Simultaneous variant of Rivkin et al., arXiv:2606.29533v1, https://arxiv.org/pdf/2606.29533v1, Theorems 4 and 5, Sections 3.2–3.4, pp. 9–13, using the finite minimax potential construction.

import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model
import Definitions.hex_dc.hex_19.Def_DownstreamSwap_Protocol

namespace DownstreamSwap

theorem uniform (d T : ℕ) (hd : 1 ≤ d) (ht : 2 ≤ T) (C : Set (Fin d → ℝ))
    (hC : C.Nonempty) (hc : Convex ℝ C) (hcomp : IsCompact C) (hcube : C ⊆ cube d) :
    ∃ F : Strategy d, IsStrategyIn C F ∧ ∀ A, IsStrategyIn C A → ∀ L : ℝ, 0 ≤ L →
      IsLipBound C L → ∀ δ : ℝ, 0 < δ →
      law F A T {π | ¬ ((∀ t, (π t).1 ∈ C ∧ (π t).2 ∈ C) ∧
        ∀ (k : ℕ) [NeZero k], mdsr C k π ≤
          40*d*(1+L)*Real.sqrt (k*T*Real.log (T/δ)))} ≤ ENNReal.ofReal δ := by sorry

end DownstreamSwap
