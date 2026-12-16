-- Prove2me | Theorems.hex_d4.hex_f5.Thm_Chemotaxis_Paper1_exists_capWeightedMovingHeat_rawDQL2_le_const_add_invSqrt
-- name    : Chemotaxis.Paper1.exists_capWeightedMovingHeat_rawDQL2_le_const_add_invSqrt
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:27:51.747893+00:00
-- url     : https://prove2.me/theorems/d4f5651c-69b9-5e10-8adb-a9128d7c2c16
-- title:
--   Capped-weight moving heat estimate for spatial difference quotients
-- statement:
--   Let $\eta\ge0$ be the weight rate, $R\in\mathbb R$ the cap location, $c\in\mathbb R$ the frame speed, and $0<t\le T$ the evaluation time and time horizon. Let $h\in\mathbb R$ be a spatial increment with $0<|h|\le1$, and let $F\ge0$ be the input norm bound. For a spatial coordinate $x\in\mathbb R$, set $w(x)=e^{2\eta x}/(1+e^{2\eta(x-R)})$ and $G=e^{(\eta^2+|c|\eta)T}$. Let $f$ be a bounded uniformly continuous real-valued function on $\mathbb R$. Assume that $w(y)|f(y)|^2$ is Lebesgue integrable in $y\in\mathbb R$ and that its integral is at most $F^2$. Write $D_{\eta,h}f(x)=\eta f(x)+(f(x+h)-f(x))/h$ for the modified spatial difference quotient, and write $H_t$ for whole-line heat evolution at time $t$, given by convolution with the Gaussian kernel $(4\pi t)^{-1/2}e^{-r^2/(4t)}$ in the spatial displacement $r$. Here $\pi$ is the circle constant.
--
--   1. There exists a real $Z\in L^2(\mathbb R)$ that agrees Lebesgue almost everywhere with the heat evolution of the modified quotient evaluated at $x+ct$ and multiplied by $\sqrt{w(x)}$.
--   2. The same $Z$ satisfies the displayed bound in the real Lebesgue $L^2$ norm.
--   $$
--   \begin{gathered}
--   Z(x)=\sqrt{w(x)}\,(H_tD_{\eta,h}f)(x+ct)\quad\text{for Lebesgue-almost every }x\in\mathbb R,\\
--   \|Z\|_{L^2(\mathbb R)}\le\left[2G\eta+e^{\eta}\left(2G\eta+2G\frac{2}{\sqrt{4\pi}}\,t^{-1/2}\right)\right]F.
--   \end{gathered}
--   $$
--
--   The estimate controls the capped-weight heat evolution of the modified quotient by the initial weighted norm bound, with an explicit $t^{-1/2}$ term and no dependence on the admissible increment $h$ in the bound.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityHomogeneousRawDQ.lean, lines 29-210, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
import Definitions.hex_7d.hex_e6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityMild
import Definitions.hex_a3.hex_83.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQIdentity
import Definitions.hex_df.hex_7e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityTime
import Mathlib

set_option maxSynthPendingDepth 3

open MeasureTheory Real Set
open Chemotaxis
open Chemotaxis.Paper1

theorem Chemotaxis.Paper1.exists_capWeightedMovingHeat_rawDQL2_le_const_add_invSqrt
    {eta R c t h T F : ℝ}
    (heta : 0 ≤ eta) (ht : 0 < t) (htT : t ≤ T)
    (hh : h ≠ 0) (habs : |h| ≤ 1) (hF : 0 ≤ F)
    (f : WholeLineBUC)
    (hcap : Integrable (fun y : ℝ =>
      capWeight eta R y * |f.1 y| ^ 2))
    (henergy : (∫ y : ℝ,
      capWeight eta R y * |f.1 y| ^ 2) ≤ F ^ 2) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x => capWeightSqrt eta R x *
        movingFrameHeatOp c t
          (rawSpatialDifferenceQuotient eta h f.1) x) ∧
      ‖Z‖ ≤
        ((2 * capMildGrowthBound eta c T * eta) +
          Real.exp eta *
            (2 * capMildGrowthBound eta c T * eta +
              (2 * capMildGrowthBound eta c T *
                (2 / Real.sqrt (4 * Real.pi))) *
                  t ^ (-(1 / 2 : ℝ)))) * F := by sorry
