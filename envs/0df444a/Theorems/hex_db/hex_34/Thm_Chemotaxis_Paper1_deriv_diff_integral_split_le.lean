-- Prove2me | Theorems.hex_db.hex_34.Thm_Chemotaxis_Paper1_deriv_diff_integral_split_le
-- name    : Chemotaxis.Paper1.deriv_diff_integral_split_le
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:01:35.443004+00:00
-- url     : https://prove2.me/theorems/db349f0f-86a6-520b-ad84-82ca4df66363
-- title:
--   Conditional interior and tail estimate for the exponential kernel
-- statement:
--   Take real chemotaxis parameters $m,\alpha,\gamma,\chi$ with $m,\alpha,\gamma\ge1$ and no additional restriction on $\chi$. Only the power exponent $\gamma$ enters the estimate. Let $M\ge0$ be a real bound and let $u,v\colon\mathbb R\to\mathbb R$ be continuous bounded functions with $0\le u(y)\le M$ and $0\le v(y)\le M$ for every $y\in\mathbb R$. Take real radii $R,R'$ with $0<R\le R'$. The estimate is conditional on a real error bound $s$ satisfying $|u(y)-v(y)|\le s$ for every $y\in[-R',R']$. Write $L=\gamma M^{\gamma-1}$ for the power Lipschitz constant on $[0,M]$. For every evaluation point $x\in[-R,R]$,
--   $$
--   \int_{\mathbb R}e^{-|x-y|}\,|u(y)^\gamma-v(y)^\gamma|\,dy
--   \le 2Ls+4M^\gamma e^R e^{-R'}.
--   $$
--
--   The estimate separates the contribution controlled by the profile difference on $[-R',R']$ from the contribution of the two exterior tails. The tail bound depends on the distance $R'-R$ between the two interval boundaries.
-- source:
--   Chemotaxis/Paper1/WaveFrozenEllipticDep.lean, lines 317-509, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ae.hex_7d.Def_Chemotaxis_Paper1_TravelingWaveDefinitions
import Definitions.hex_b1.hex_55.Def_Chemotaxis_Paper1_WaveRotheStep
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open Chemotaxis

theorem Chemotaxis.Paper1.deriv_diff_integral_split_le
    (p : CMParams) {u v : ℝ → ℝ} {M R R' s : ℝ}
    (hM : 0 ≤ M)
    (hu_nn : ∀ y, 0 ≤ u y) (hu_le : ∀ y, u y ≤ M)
    (hv_nn : ∀ y, 0 ≤ v y) (hv_le : ∀ y, v y ≤ M)
    (hs : ∀ y ∈ Set.Icc (-R') R', |u y - v y| ≤ s)
    (hR : 0 < R) (hRR' : R ≤ R') {x : ℝ} (hx : x ∈ Set.Icc (-R) R)
    (hu : IsCUnifBdd u) (hv : IsCUnifBdd v) :
    (∫ y, Real.exp (-|x - y|) * |(u y) ^ p.γ - (v y) ^ p.γ|) ≤
      2 * (rpowLip p.γ M * s) + 4 * (M ^ p.γ * (Real.exp R * Real.exp (-R'))) := by sorry
