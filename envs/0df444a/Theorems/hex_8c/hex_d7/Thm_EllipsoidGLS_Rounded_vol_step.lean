-- Prove2me | Theorems.hex_8c.hex_d7.Thm_EllipsoidGLS_Rounded_vol_step
-- name    : EllipsoidGLS.Rounded.vol_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:02:28.658196+00:00
-- url     : https://prove2.me/theorems/8cd7cdb4-3851-5261-bfc2-7934a30df314
-- title:
--   Per-step volume decrease $\mu(E_{k+1})\le e^{-1/(4n)}\mu(E_k)$ of the rounded ellipsoid method
-- statement:
--   Consider a run of the rounded ellipsoid method of §2 of the paper for a convex body $(K,a_0,r,R)$ in $\mathbb R^n$, $n\ge2$, objective $c$ with $\|c\|\ge1$, and accuracy $0<\varepsilon<r$, with $R\ge1$: the step number is $N=4n^2\lceil\log(2R^2\|c\|/(r\varepsilon))\rceil$, the oracle precision is $\delta=R^24^{-N}/(300n)$, and every entry of $x_{k+1}$, $A_{k+1}$ is within $2^{-p}$, $p=5N$, of the corresponding entry of $x_k^*$, $A_k^*$ from (7)–(8), with $A_{k+1}$ symmetric. Let $E_k=\{x:(x-x_k)^{\mathsf T}A_k^{-1}(x-x_k)\le1\}$ and let $\mu$ be Lebesgue measure. Then for every $k<N$
--
--   $$\mu(E_{k+1})\le e^{-1/(4n)}\,\mu(E_k).$$
--
--   The exact update (8) multiplies the volume by $\bigl(\tfrac{2n^2+3}{2n^2}\bigr)^{n/2}\sqrt{\tfrac{n-1}{n+1}}$, which is at most $e^{-1/(4n)}e^{-1/(3n^3)}$; the rounding of $A_k^*$ changes the volume by a factor that is absorbed by the second exponential. Iterating gives the bound $\mu(E_N)\le e^{-N/(4n)}\mu(E_0)$ of (32), and it implies Lemma (2.2).
--
--   **Formalization Note** The run is the platform predicate `IsRoundedRun`, $E_k$ is `LinearOptimization.ellipsoid (x k) (A k)`, and the inequality is between extended nonnegative reals.
-- source:
--   Grötschel–Lovász–Schrijver, Combinatorica 1 (1981) 169–197, https://doi.org/10.1007/bf02579273, Lemma (2.2), p. 175 and (32), p. 176 (the rate e^{-N/4n} in (32) needs the per-step factor e^{-1/(4n)}).

import Mathlib
import Definitions.hex_a5.hex_93.Def_LinearOptimization_Ellipsoid
import Definitions.hex_6e.hex_ae.Def_EllipsoidGLS_Rounded_Basic
import Definitions.hex_7d.hex_cd.Def_EllipsoidGLS_Rounded_Run

namespace EllipsoidGLS.Rounded

open Matrix

theorem vol_step
    {n : ℕ} (hn : 2 ≤ n) (K : Set (Fin n → ℝ)) (a₀ c : Fin n → ℝ) (r R ε : ℝ)
    (hK : IsConvexBody K a₀ r R) (hc : 1 ≤ euclNorm c) (hε : 0 < ε) (hεr : ε < r)
    (hR : 1 ≤ R)
    (N : ℕ) (hN : N = itN n R r ε c)
    (x : ℕ → Fin n → ℝ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (feas : ℕ → Prop)
    (a d : ℕ → Fin n → ℝ)
    (hrun : IsRoundedRun K c a₀ R (itDelta n N R) (itP N) N x A feas a d) :
    ∀ k < N,
      MeasureTheory.volume (LinearOptimization.ellipsoid (x (k + 1)) (A (k + 1))) ≤
        ENNReal.ofReal (Real.exp (-1 / (4 * (n : ℝ)))) *
          MeasureTheory.volume (LinearOptimization.ellipsoid (x k) (A k)) := by sorry

end EllipsoidGLS.Rounded
