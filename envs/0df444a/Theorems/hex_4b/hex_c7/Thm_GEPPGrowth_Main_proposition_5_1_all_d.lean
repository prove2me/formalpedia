-- Prove2me | Theorems.hex_4b.hex_c7.Thm_GEPPGrowth_Main_proposition_5_1_all_d
-- name    : GEPPGrowth.Main.proposition_5_1_all_d
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-04T15:23:36.94051+00:00
-- url     : https://prove2.me/theorems/4bc719ff-d038-527e-90de-ece7e8dcf353
-- title:
--   Proposition 5.1 in every dimension — Isotropic growth cone probability
-- statement:
--   This is Proposition 5.1 of the paper without the restriction $d\ge4$ on the dimension. It was noted by domodus, who proved the original statement, that the dimension restriction is not needed.
--
--   Let $d\ge1$ and let $v\in\mathbb R^d$ be a unit vector. Define $E\subseteq\mathbb R^d$ as
--
--   $$
--   E:=\left\{y\in\mathbb R^d\;\middle|\;v[i]^2\ge\dfrac1d,\ \|r\|_2^2\ge\dfrac d2,\text{ and }v[i]\langle v[-i],r[-i]\rangle\le0,\ \text{where }i:=\arg\max_{1\le j\le d}|y[j]|,\ r:=\dfrac{y}{y[i]}\right\}.
--   $$
--
--   Then
--
--   $$
--   \Pr_{y\sim N(0,I_d)}(y\in E)\ge\dfrac{0.16^d}{2d}.
--   $$
--
--   This gives the isotropic probability of the full growth cone; the paper states it for $d\ge4$.
--
--   Differences from the source:
--   - encoding: 1-based finite matrix and vector coordinates → zero-based Fin coordinates and explicitly translated dimensions; reason: a relabeling of every source instance; all arithmetic exponents remain real
--   - encoding: a maximizing pivot with arbitrary ties → an arbitrary maximizing selector, with outer probability and no measurability hypothesis on that selector; reason: retains every tie resolution; the source positive definite Gaussian laws give zero mass to tie columns
--   - strengthening: the dimension restriction (formally `3 ≤ d` for vectors of length `d+1`) is dropped; reason: the published proof of the original statement does not use it
-- source:
--   Daniel Spielman, Xifan Yu, STOC 2027 submission #1176 (October 2026), Proposition 5.1, printed p.16, PDF p.17 (variant without the dimension hypothesis)

import Definitions.hex_33.hex_eb.Def_GEPPGrowth_Main_Process
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix
noncomputable section

namespace GEPPGrowth.Main

/-- Proposition 5.1, printed p.16 / PDF p.17. Every maximizing selector and every unit v; all three cone conditions. Gaussian ties have measure zero. Variant without the hypothesis `3 ≤ d`. -/
theorem proposition_5_1_all_d (d : ℕ) (v : Vec (d+1)) (hv : sqLength v = 1)
    (p : Vec (d+1) → Fin (d+1))
    (hmax : ∀ y, IsMaxPivot y (p y)) :
    (0.16:ℝ)^(d+1) / (2*((d+1:ℕ):ℝ)) ≤
      prob (normal (1 : Mat (d+1))) (growthConeWith p v) := by sorry

end GEPPGrowth.Main
