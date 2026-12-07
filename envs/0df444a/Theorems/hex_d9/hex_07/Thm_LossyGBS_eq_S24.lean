-- Prove2me | Theorems.hex_d9.hex_07.Thm_LossyGBS_eq_S24
-- name    : LossyGBS.eq_S24
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:00.452232+00:00
-- url     : https://prove2.me/theorems/d90779af-bd6f-5b73-83b8-a7f17363932e
-- title:
--   Eq. (S24) — potential drift $\mathcal G\Phi\le(-3+10\|Y\|)\Phi$ and local cost $\sum_i\lambda_ie_i\le A_{r,\eta}\Phi$, with the exact generator (S22)
-- statement:
--   Let $r>0$, $N\le M$, $V$ an isometry, $0<\eta<1$ and $b=\eta/(1-\eta)$. Let $K$ be reached by the centered sampler at cumulative time $t$. Put $s=be^{-t}$, $Y=K+sP$ and $\Phi(K,s)=\operatorname{Tr}((K+sP)K^2)$, and let $\mathcal G$ be the generator of the $(K,s)$ process: the derivative along $\dot K=-K-K^2$, $\dot s=-s$, plus the jump terms $\sum_i\lambda_i[f(K+\Delta_i,s)-f(K,s)]$. Then:
--
--   1. **(S22)**
--   $$\mathcal G\Phi=-3\Phi+\sum_i\lambda_i\operatorname{Tr}\big[(3Y-2sP)\Delta_i^2+\Delta_i^3\big];$$
--   2. **drift bound**
--   $$\mathcal G\Phi\le-3\Phi+10\operatorname{Tr}(Y^2K^2)\le(-3+10\|Y\|)\Phi;$$
--   3. **local cost**
--   $$\sum_i\lambda_ie_i\le A_{r,\eta}\Phi,\qquad A_{r,\eta}=\frac{2C_*}{(1/2-\eta d_r)^2},$$
--   where $e_i$ is the trace distance between the photon-subtracted state and its Gaussian replacement at $K$.
--
--   Below the threshold $\|Y\|<3/10$ the potential decreases on average while paying for the local errors, which is what Eq. (S26) integrates.
--
--   Differences from the source:
--   - reading: along every candidate trajectory (time t) → Reachable K₀ K t: finitely many no-click flow segments of any duration τ ≥ 0 and resets at outputs with λ_i > 0, starting from (K₀, 0); reason: these are exactly the states the sampler can visit, with the cumulative fictitious time
--   - encoding: generator G Φ (expected rate of change of Φ_t) → generator f K s = d/dτ|₀ f(F_τ K, s e^{−τ}) + ∑ᵢ λᵢ(K)[f(K + ∆ᵢ, s) − f(K, s)]; reason: the paper's description of G on p. 4 and in Sec. SII E
--   - encoding: ‖Y‖ → opNorm Y, the ℓ² operator norm; reason: the spectral norm of the symmetric matrix Y
--   - encoding: e_i at the current state → resetError K i: traceDist between subtracted (gaussState (I/2 + K)) and gaussState (I/2 + K + ∆_i); reason: the Gaussian states at the current covariance, unique as in the target encoding
-- source:
--   Youngrong Lim, Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root Regime, arXiv:2610.06526v1, Eqs. (S22), (S24), SM p. 4 (PDF 10); Eqs. (13)–(14), p. 4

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

/-- **Eq. (S24)** with the exact generator **(S22)** (arXiv:2610.06526v1, SM p. 4, PDF 10; Eqs. (13),
(14), p. 4).  Let `r > 0`, `N ≤ M`, `V` an isometry, `0 < η < 1`, `b = η/(1 − η)`.  At every
state `K` reached by the sampler at cumulative time `t`, with `s = b e^{−t}`, `Y = K + sP` and
`Φ(K, s) = Tr((K + sP)K²)`:
1. (S22) `G Φ = −3Φ + ∑ᵢ λᵢ Tr[(3Y − 2sP)∆ᵢ² + ∆ᵢ³]`;
2. `G Φ ≤ −3Φ + 10 Tr(Y²K²) ≤ (−3 + 10‖Y‖)Φ`;
3. `∑ᵢ λᵢ eᵢ ≤ A_{r,η} Φ`, `A_{r,η} = 2C_*/(1/2 − η d_r)²`. -/
theorem eq_S24 (r : ℝ) (hr : 0 < r) (N M : ℕ) (hNM : N ≤ M) (V : Matrix (Fin M) (Fin N) ℂ)
    (hV : IsIsometry V) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (K : Cov M) (t : ℝ)
    (hK : Reachable (initialCov r η V) K t) :
    let s := shiftB η * Real.exp (-t)
    let Y := shiftY V s K
    generator (fun K' s' => phi V s' K') K s =
        -3 * phi V s K + ∑ i, rate K i *
          (((3 : ℝ) • Y - (2 * s) • occProj V) * jump K i * jump K i +
            jump K i * jump K i * jump K i).trace ∧
    generator (fun K' s' => phi V s' K') K s ≤ -3 * phi V s K + 10 * (Y * Y * K * K).trace ∧
    -3 * phi V s K + 10 * (Y * Y * K * K).trace ≤ (-3 + 10 * opNorm Y) * phi V s K ∧
    ∑ i, ENNReal.ofReal (rate K i) * resetError K i ≤ ENNReal.ofReal (Arη r η * phi V s K) := by sorry

end LossyGBS
