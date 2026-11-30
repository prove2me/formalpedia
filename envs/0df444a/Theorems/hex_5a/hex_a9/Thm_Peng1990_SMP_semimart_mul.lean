-- Prove2me | Theorems.hex_5a.hex_a9.Thm_Peng1990_SMP_semimart_mul
-- name    : Peng1990.SMP.semimart_mul
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:26:46.776708+00:00
-- url     : https://prove2.me/theorems/5aa9ecc1-3654-4aea-9484-ede29282f440
-- title:
--   Itô's product rule
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$, $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration, and $L^2_{\mathcal F}(0,T)$ denotes the progressively measurable processes $H$ with $E\int_0^T|H(s)|^2ds<\infty$. Call $X$ a semimartingale with data $(X_0,a,\gamma)$ on $[0,T]$ if $X$ is progressive, $X_0\in L^2$, $a,\gamma^1,\dots,\gamma^d\in L^2_{\mathcal F}(0,T)$, and for every $t\le T$, almost surely,
--   $$X(t)=X_0+\int_0^ta(s)\,ds+\sum_{j=1}^d\int_0^t\gamma^j(s)\,dB^j(s).$$
--   Let $X$ and $Y$ be semimartingales with data $(X_0,a,\gamma)$ and $(Y_0,b,\delta)$, and assume the fourth-moment conditions $X_0,Y_0\in L^4$ and $E\int_0^T(|a|^4+|b|^4+|\gamma^j|^4+|\delta^j|^4)\,ds<\infty$. Then $XY$ is a semimartingale with data
--   $$\Big(X_0Y_0,\ \ Xb+aY+\sum_j\gamma^j\delta^j,\ \ X\delta+\gamma Y\Big),$$
--   i.e. $d(XY)=X\,dY+Y\,dX+\sum_j\gamma^j\delta^j\,dt$.
--
--   This is used in the duality step, which pairs the variational processes $y_1,y_2$ with the adjoint processes, and in the energy estimates for BSDEs.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. Itô's formula for products (Ikeda-Watanabe, Ch. II, Thm 5.1)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.semimart_mul {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {X Y : ℝ≥0 → Ω → ℝ} {X0 Y0 : Ω → ℝ} {a b : ℝ≥0 → Ω → ℝ}
  {γ δ : Fin d → ℝ≥0 → Ω → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B)
  (hX : Peng1990.SMP.IsSemimart (Peng1990.SMP.brownianFiltration hB) P T B X X0 a γ)
  (hY : Peng1990.SMP.IsSemimart (Peng1990.SMP.brownianFiltration hB) P T B Y Y0 b δ) (hX0 : MemLp X0 4 P)
  (hY0 : MemLp Y0 4 P) (ha : Peng1990.SMP.LmF (Peng1990.SMP.brownianFiltration hB) P T 4 a)
  (hb : Peng1990.SMP.LmF (Peng1990.SMP.brownianFiltration hB) P T 4 b)
  (hγ : ∀ (j : Fin d), Peng1990.SMP.LmF (Peng1990.SMP.brownianFiltration hB) P T 4 (γ j))
  (hδ : ∀ (j : Fin d), Peng1990.SMP.LmF (Peng1990.SMP.brownianFiltration hB) P T 4 (δ j)) :
    IsSemimart (brownianFiltration hB) P T B (fun t ω => X t ω * Y t ω) (fun ω => X0 ω * Y0 ω)
      (fun s ω => X s ω * b s ω + a s ω * Y s ω + ∑ j, γ j s ω * δ j s ω)
      (fun j s ω => X s ω * δ j s ω + γ j s ω * Y s ω) := by sorry
