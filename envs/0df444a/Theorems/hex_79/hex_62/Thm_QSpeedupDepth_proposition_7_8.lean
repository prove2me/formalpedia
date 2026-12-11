-- Prove2me | Theorems.hex_79.hex_62.Thm_QSpeedupDepth_proposition_7_8
-- name    : QSpeedupDepth.proposition_7_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:22.150582+00:00
-- url     : https://prove2.me/theorems/7962575b-b679-5f1d-9349-362aaff47147
-- title:
--   Proposition 7.8 (p. 28): Σ(r−r'+1)² p_{r'} ≥ (6/π²)(Σ√p_{r'})²
-- statement:
--   For all $N,r$, probability distributions $D^{(1)},\dots,D^{(r)}$ on subsets of $[N]$ and $x,y\in\{0,1\}^N$, with $p_{r'}=\Pr_{S\sim D^{(r')}}[x_S\ne y_S]$:
--   $$\sum_{r'\in[r]}(r-r'+1)^2p_{r'}\ \ge\ \frac6{\pi^2}\Big(\sum_{r'\in[r]}\sqrt{p_{r'}}\Big)^2.$$
--
--   Differences from the source:
--   - encoding: rounds r′ ∈ [r] → k : Fin r with r′ = k + 1, weight (r − k)²; reason: reindexing
-- source:
--   arXiv:2608.19158v1, Proposition 7.8, p. 28

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Proposition 7.8** (arXiv:2608.19158v1, p. 28). For distributions `D^{(1)}, …, D^{(r)}` and
`x, y`: `Σ_{r'} (r − r' + 1)² Pr_{D^{(r')}}[x_S ≠ y_S] ≥ (6/π²) (Σ_{r'} √Pr_{D^{(r')}}[x_S ≠ y_S])²`
(`k : Fin r` is the round `r' = k + 1`). -/
theorem proposition_7_8 : ∀ (N r : ℕ) (D : Fin r → SetDist N), (∀ k, IsSetDist (D k)) →
    ∀ x y : Cube N,
      6 / Real.pi ^ 2 * (∑ k : Fin r, Real.sqrt (prS (D k) (fun S => ∃ i ∈ S, x i ≠ y i))) ^ 2 ≤
        ∑ k : Fin r, ((r : ℝ) - k) ^ 2 * prS (D k) (fun S => ∃ i ∈ S, x i ≠ y i) := by sorry

end QSpeedupDepth
