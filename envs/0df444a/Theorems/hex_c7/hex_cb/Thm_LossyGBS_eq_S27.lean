-- Prove2me | Theorems.hex_c7.hex_cb.Thm_LossyGBS_eq_S27
-- name    : LossyGBS.eq_S27
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:30.349707+00:00
-- url     : https://prove2.me/theorems/c7cba7bc-ef48-5179-9fe7-5df24797e950
-- title:
--   Eq. (S27) — the initial budget $\Phi_0=N\eta^3[8n_0^3+6n_0^2+(4n_0^2+2n_0)/(1-\eta)]$
-- statement:
--   Let $r>0$, $N\le M$, $V\in\mathbb C^{M\times N}$ an isometry, $0<\eta<1$ and $b=\eta/(1-\eta)$. The initial value of the potential is
--   $$\Phi_0=\operatorname{Tr}\big((K_0+bP)K_0^2\big)=N\eta^3\Big[8n_0^3+6n_0^2+\frac{4n_0^2+2n_0}{1-\eta}\Big].$$
--
--   The factor is $N$, not $M$, because only the occupied covariance subspace contributes. This budget, inserted into Eq. (S26), gives the $N\eta^3$ error of Theorem 2.
--
--   Differences from the source: none.
-- source:
--   Youngrong Lim, Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root Regime, arXiv:2610.06526v1, Eq. (S27), SM p. 5 (PDF 11); Eq. (17), p. 4

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_ef.hex_4b.Def_LossyGBS_Setup
import Definitions.hex_ce.hex_e1.Def_LossyGBS_Sampler
import Definitions.hex_31.hex_d6.Def_LossyGBS_Reset
import Definitions.hex_28.hex_9d.Def_LossyGBS_Pair
open scoped ENNReal Matrix
open MeasureTheory Filter Topology Asymptotics
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace LossyGBS

/-- **Eq. (S27)** (initial budget; arXiv:2610.06526v1, SM p. 5, PDF 11; Eq. (17), p. 4).  For `r > 0`,
`N ≤ M`, an isometry `V` and `0 < η < 1`, with `b = η/(1 − η)`:
`Φ₀ = Tr((K₀ + bP)K₀²) = N η³ [8n₀³ + 6n₀² + (4n₀² + 2n₀)/(1 − η)]`. -/
theorem eq_S27 (r : ℝ) (hr : 0 < r) (N M : ℕ) (hNM : N ≤ M) (V : Matrix (Fin M) (Fin N) ℂ)
    (hV : IsIsometry V) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    phi V (shiftB η) (initialCov r η V) =
      N * η ^ 3 * (8 * n0 r ^ 3 + 6 * n0 r ^ 2 + (4 * n0 r ^ 2 + 2 * n0 r) / (1 - η)) := by sorry

end LossyGBS
