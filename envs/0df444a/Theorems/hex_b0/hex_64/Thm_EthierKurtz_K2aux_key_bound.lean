-- Prove2me | Theorems.hex_b0.hex_64.Thm_EthierKurtz_K2aux_key_bound
-- name    : EthierKurtz.K2aux.key_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:31:24.939065+00:00
-- url     : https://prove2.me/theorems/b06467bc-0d88-44c2-bfc7-19ea09b4f51a
-- title:
--   Single-space bound for the generator identity at a localizing time
-- statement:
--   This is the single-space estimate for a fixed localizing stopping time.
--
--   Let $X,B,A$ be adapted càdlàg processes on a filtered probability space, and let $\tau$ be the exit time of $X$ from the ball of radius $r$. Let $f\in C^2$ with bounds $|f|\le C_0$, $\|Df\|\le C_1$, $\|D^2f\|\le C_2$, $|Gf|\le G$ and moduli $\omega_1,\omega_2$ as in `pathwise_main`, and assume $Gf=0$ outside $B(0,\rho)$ with $\rho<r$. Let $\theta\le\tau\wedge t$ be a stopping time, and let $F\in\mathcal F_0$ with $\theta=0$ off $F$. Assume:
--
--   1. on $F$, before $\theta$, the discrepancies $|B^i-\int_0^\cdot b_i(X)|$ and $|A^{ij}-\int_0^\cdot a_{ij}(X)|$ are at most $\iota$ plus the current jump;
--   2. $X$ oscillates by at most $\varepsilon$ in each grid cell before $\theta$;
--   3. the processes $(X^i-B^i)^\theta$ and $\big((X^i-B^i)(X^j-B^j)-A^{ij}\big)^\theta$ are martingales;
--   4. $P(\theta<\tau\wedge t)\le P_B$.
--
--   Then for every $\mathcal F_s$-measurable $H$ with $|H|\le C_H$,
--
--   $$
--   \Big|\mathbb E\Big[\Big(f(X^\tau_t)-f(X^\tau_s)-\int_s^tGf(X^\tau_u)\,du\Big)H\Big]\Big|\le C_H\Big(\mathrm{k2base}(\dots,\iota,J_X,J_B,J_A)+\big((t-s)G+2(2C_0+(t-s)G)\big)P_B\Big),
--   $$
--
--   where $J_X$, $J_B$ and $\sum_{ij}J_{A^{ij}}$ are the expected maximal jumps (squared for $X,B$) up to $t\wedge\tau$, and `k2base` is the explicit error function of `EthierKurtz_K2grid`.
-- source:
--   Ethier & Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Chapter 7, Theorem 4.1 (proof of the localized generator identity, pp. 354-356)

import Mathlib
import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_46.hex_83.Def_EthierKurtz_expectedStoppedMaxJump
import Definitions.hex_8a.hex_3e.Def_EthierKurtz_diffusionDiscrepancy
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_3e.hex_bb.Def_EthierKurtz_K2grid

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

theorem key_bound {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ha : Continuous a)
    (hb : Continuous b) (P : Measure Ω) [IsProbabilityMeasure P]
    (X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (A : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ)
    (hXad : ∀ t, Measurable[ℱ t] (X t)) (hBad : ∀ t, Measurable[ℱ t] (B t))
    (hAad : ∀ t i j, Measurable[ℱ t] (fun w => A t w i j))
    (hXpath : HasCadlagPaths X) (hBpath : HasCadlagPaths B)
    (hApath : ∀ i j, HasCadlagPaths (fun t w => A t w i j))
    (r : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f)
    (ρ : ℝ) (hρr : ρ < r) (hvan : ∀ z, ρ < ‖z‖ → diffusionMatrixOperator a b f z = 0)
    (C0 C1 C2 Cb Ca G : ℝ) (hC0 : ∀ z, |f z| ≤ C0) (hC1 : ∀ z, ‖fderiv ℝ f z‖ ≤ C1)
    (hC2 : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C2)
    (hCb : ∀ z, ‖z‖ ≤ r → ‖b z‖ ≤ Cb) (hCa : ∀ z, ‖z‖ ≤ r → ∀ i j, |a z i j| ≤ Ca)
    (hG : ∀ z, |diffusionMatrixOperator a b f z| ≤ G)
    (ε ω1 ω2 : ℝ) (hε : 0 < ε)
    (hω1 : ∀ z z', dist z z' ≤ ε → ‖fderiv ℝ f z - fderiv ℝ f z'‖ ≤ ω1)
    (hω2 : ∀ z z', dist z z' ≤ 2 * ε →
      ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) z'‖ ≤ ω2)
    (hCbp : 0 ≤ Cb) (hCap : 0 ≤ Ca) (hω1p : 0 ≤ ω1)
    (s t : ℝ≥0) (hst : s ≤ t) (N : ℕ) (hN : 0 < N) (ι : ℝ) (hι : 0 < ι)
    (H : Ω → ℝ) (hH : StronglyMeasurable[ℱ s] H) (CH : ℝ) (hCH : ∀ w, |H w| ≤ CH)
    (hJX : expectedStoppedMaxJump P X 2 t (diffusionExit X r) ≠ ∞)
    (hJB : expectedStoppedMaxJump P B 2 t (diffusionExit X r) ≠ ∞)
    (hJA : ∀ i j, expectedStoppedMaxJump P (fun t w => A t w i j) 1 t (diffusionExit X r) ≠ ∞)
    (θ : Ω → WithTop ℝ≥0) (hθ : IsStoppingTime ℱ θ)
    (hθτ : ∀ w, θ w ≤ diffusionExit X r w) (hθt : ∀ w, θ w ≤ t)
    (F : Set Ω) (hF : MeasurableSet[ℱ 0] F) (hθF : ∀ w, w ∉ F → θ w = 0)
    (hDB : ∀ w ∈ F, ∀ i (v : ℝ≥0), (v : WithTop ℝ≥0) ≤ θ w →
      |B v w i - ∫ u in (0 : ℝ)..(v : ℝ), b (X u.toNNReal w) i| ≤
        ι + (if 0 < v then ‖B v w - Function.leftLim (fun u => B u w) v‖ else 0))
    (hDA : ∀ w ∈ F, ∀ i j (v : ℝ≥0), (v : WithTop ℝ≥0) ≤ θ w →
      |A v w i j - ∫ u in (0 : ℝ)..(v : ℝ), a (X u.toNNReal w) i j| ≤
        ι + (if 0 < v then ‖A v w i j - Function.leftLim (fun u => A u w i j) v‖ else 0))
    (hgrid : ∀ w, ∀ k < N, ∀ v : ℝ≥0, gp s t N k ≤ v → v < gp s t N (k + 1) →
      (v : WithTop ℝ≥0) < θ w → ‖X v w - X (gp s t N k) w‖ ≤ ε)
    (hMθ : ∀ i, Martingale (stoppedProcess (fun t w => X t w i - B t w i) θ) ℱ P)
    (hMMθ : ∀ i j, Martingale (stoppedProcess (fun t w => (X t w i - B t w i) *
      (X t w j - B t w j) - A t w i j) θ) ℱ P)
    (PB : ℝ) (hPB : P.real {w | θ w < min (diffusionExit X r w) t} ≤ PB) :
    |∫ w, (f (stoppedProcess X (diffusionExit X r) t w) -
        f (stoppedProcess X (diffusionExit X r) s w) -
        ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f
          (stoppedProcess X (diffusionExit X r) u.toNNReal w)) * H w ∂P| ≤
      CH * (k2base d C1 C2 Cb Ca G ω1 ω2 ε r ρ ((t : ℝ) - s) N ι
        (expectedStoppedMaxJump P X 2 t (diffusionExit X r)).toReal
        (expectedStoppedMaxJump P B 2 t (diffusionExit X r)).toReal
        (∑ i, ∑ j, (expectedStoppedMaxJump P (fun t w => A t w i j) 1 t
          (diffusionExit X r)).toReal) +
        (((t : ℝ) - s) * G + 2 * (2 * C0 + ((t : ℝ) - s) * G)) * PB) := by sorry
