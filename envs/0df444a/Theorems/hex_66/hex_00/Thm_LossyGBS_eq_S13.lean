-- Prove2me | Theorems.hex_66.hex_00.Thm_LossyGBS_eq_S13
-- name    : LossyGBS.eq_S13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:10.737479+00:00
-- url     : https://prove2.me/theorems/6600fd80-8491-5772-b10c-3153e719749d
-- title:
--   Eq. (S13) — relative jump bound along every trajectory: $\operatorname{Tr}(Y^{-1}\Delta_i)\le2$, $0\preceq\Delta_i\preceq2Y$, $\sum_i\lambda_i\Delta_i=K^2$
-- statement:
--   Let $r>0$, $N\le M$, $V\in\mathbb C^{M\times N}$ an isometry, $0<\eta<1$ and $b=\eta/(1-\eta)$. Let $K$ be a covariance perturbation reached by the centered sampler from $K_0$ at cumulative fictitious time $t$, through finitely many no-click flow segments and Gaussian resets. Put $Y=K+be^{-t}P$. Then:
--
--   1. $Y\succeq0$;
--   2. for every output $i$ with $\lambda_i>0$,
--   $$\operatorname{Tr}(Y^{-1}\Delta_i)\le2,\qquad 0\preceq\Delta_i\preceq2Y,$$
--   where all inverses act on $\operatorname{ran}P$;
--   3. $\sum_i\lambda_i\Delta_i=K^2$.
--
--   No positive lower bound on any output occupation is needed, and the estimate does not depend on the number of vacuum inputs. It is the input to the generator bound (S24).
--
--   Differences from the source:
--   - reading: along every candidate trajectory (time t) → Reachable K₀ K t: finitely many no-click flow segments of any duration τ ≥ 0 and resets at outputs with λ_i > 0, starting from (K₀, 0); reason: these are exactly the states the sampler can visit, with the cumulative fictitious time
--   - encoding: Y⁻¹ with all inverses acting on ran P → restrictedInv P Y = (Y + (I − P))⁻¹ − (I − P); reason: for Y = PYP invertible on ran P this is the inverse of Y on ran P extended by 0 on ker P
--   - reading: (S13) together with Y_t ⪰ 0 of Eq. (12) → adds the clause Y ⪰ 0; reason: Eq. (12) (p. 3) states the same estimate with Y_t ⪰ 0; it is part of the display there
-- source:
--   Youngrong Lim, Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root Regime, arXiv:2610.06526v1, Eq. (S13), SM p. 3 (PDF 9); Eq. (12), p. 3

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

/-- **Eq. (S13)** (relative jump bound; arXiv:2610.06526v1, SM p. 3, PDF 9; also Eq. (12), p. 3).
Let `r > 0`, `N ≤ M`, `V` an isometry, `0 < η < 1`, `b = η/(1 − η)`.  For every covariance
perturbation `K` reached by the sampler from `K₀` (finitely many no-click flow segments and resets)
at cumulative time `t`, with `Y = K + b e^{−t} P`: `Y ⪰ 0`, and for every output `i` with
`λ_i > 0`, `Tr(Y⁻¹∆_i) ≤ 2` (inverse on `ran P`) and `0 ⪯ ∆_i ⪯ 2Y`; moreover
`∑ᵢ λᵢ ∆ᵢ = K²`. -/
theorem eq_S13 (r : ℝ) (hr : 0 < r) (N M : ℕ) (hNM : N ≤ M) (V : Matrix (Fin M) (Fin N) ℂ)
    (hV : IsIsometry V) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (K : Cov M) (t : ℝ)
    (hK : Reachable (initialCov r η V) K t) :
    let Y := shiftY V (shiftB η * Real.exp (-t)) K
    Y.PosSemidef ∧
    (∀ i : Fin M, 0 < rate K i →
      (restrictedInv (occProj V) Y * jump K i).trace ≤ 2 ∧
      (jump K i).PosSemidef ∧ ((2 : ℝ) • Y - jump K i).PosSemidef) ∧
    ∑ i, rate K i • jump K i = K * K := by sorry

end LossyGBS
