-- Prove2me | Theorems.hex_5d.hex_f4.Thm_AvramDividend_BailOut_double_barrier_exists_zero
-- name    : AvramDividend.BailOut.double_barrier_exists_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:32:19.524142+00:00
-- url     : https://prove2.me/theorems/5df4950d-7db2-5961-9250-9abac43e89b0
-- title:
--   Existence of $\bar\pi_{0,0}$ for compound Poisson with drift
-- statement:
--   Existence of the double-barrier strategy with $a=0$ for a compound Poisson process with drift.
--
--   Let $X$ satisfy the standing assumptions and suppose $\sigma=0$ and $\nu(-\infty,0)<\infty$, so that $X_t=dt-S_t$ with $d>0$ and $S$ a compound Poisson subordinator. For every $x\ge0$ there is a policy $\bar\pi=(L,R)$ that keeps the risk process at $0$: almost surely $V_t=x+X_t-L_t+R_t=0$ for all $t>0$, $V_{t+}=0$ for $t\ge0$, and $dL\perp dR$ (pay the lump sum $x$ and the drift $d\,dt$ as dividends, inject every claim). This is the policy $\bar\pi_{0,0}$ of the Remark on p. 11.
-- source:
--   Avram, Palmowski, Pistorius (2007), On the optimal dividend problem for a spectrally negative Lévy process, Ann. Appl. Probab. 17(1), https://arxiv.org/abs/math/0702893, Remark p. 11

import Mathlib
import Definitions.hex_86.hex_40.Def_AvramDividend_BailOut_SpectrallyNegativeLevy
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates
import Definitions.hex_a2.hex_13.Def_AvramDividend_BailOut_BailOutProblem

open MeasureTheory
open scoped NNReal ENNReal

namespace AvramDividend.BailOut

theorem double_barrier_exists_zero {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} (Lv : SpectrallyNegativeLevy P 𝓕)
    (hL : Lv.StandingAssumptions) (hσ : Lv.triplet.σ = 0) (hν : Lv.triplet.ν (Set.Iio 0) < ⊤)
    (x : ℝ) (hx : 0 ≤ x) :
    ∃ π : Policy Ω, IsDoubleBarrier Lv 0 x π := by sorry

end AvramDividend.BailOut
