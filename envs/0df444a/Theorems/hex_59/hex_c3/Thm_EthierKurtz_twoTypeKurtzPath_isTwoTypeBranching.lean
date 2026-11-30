-- Prove2me | Theorems.hex_59.hex_c3.Thm_EthierKurtz_twoTypeKurtzPath_isTwoTypeBranching
-- name    : EthierKurtz.twoTypeKurtzPath_isTwoTypeBranching
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T11:43:15.352728+00:00
-- url     : https://prove2.me/theorems/59c31496-320d-49ed-9db2-e96dc08601b3
-- title:
--   The random-time-change construction solves the branching martingale problem
-- statement:
--   Let $\lambda_0,\lambda_1>0$ and let $\rho_0,\rho_1$ be laws on $\mathbb N^2$ with finite first moments. On a probability space $(\Omega,P)$ let $(g_{r,i},k_{r,i})_{r\in\{0,1\},i\in\mathbb N}$ be independent, with $g_{r,i}$ unit-exponential (and everywhere positive) and $k_{r,i}\sim\rho_r$. Let $Z$ be the path of the random-time-change construction
--
--   $$
--   Z(t)=z_0+\sum_{r=0}^1 C_r\Big(\lambda_r\int_0^tZ_r(s)\,ds\Big)
--   $$
--
--   driven by these gaps and offspring vectors (definition twoTypeKurtzPath). Then:
--
--   1. $Z$ solves the two-type branching martingale problem: it is jointly measurable, has càdlàg paths, and for every finitely supported $f$, $f(Z(t))-f(Z(s))-\int_s^tGf(Z(u))du$ is integrable and orthogonal to every bounded function of $Z(r_1),\dots,Z(r_k)$ with $r_i\le s$, where $G$ is the replacement generator;
--   2. $Z(0)=z_0$;
--   3. almost surely the event times are unbounded (the construction does not explode).
--
--   This is the existence half of well-posedness for the two-type branching martingale problem, in a form whose driving data can be coupled to Brownian motions.
-- source:
--   Ethier & Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), https://doi.org/10.1002/9780470316658, Ch. 6 §4 (random time change representation of Markov chains in Z^d) applied to the generator (2.1) of Ch. 9 §2.

import Definitions.hex_02.hex_47.Def_EthierKurtz_IsTwoTypeBranching
import Definitions.hex_fb.hex_91.Def_EthierKurtz_twoTypeKurtzPath

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators ContDiff

namespace EthierKurtz
/-- The random-time-change construction driven by independent unit-exponential gaps and
offspring vectors with laws `ρ r` solves the two-type branching martingale problem, it
starts from `z₀`, and almost surely its event times are unbounded (no explosion). -/
theorem twoTypeKurtzPath_isTwoTypeBranching
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rate : Fin 2 → ℝ) (hrate : ∀ i, 0 < rate i)
    (ρ : Fin 2 → Measure (ℕ × ℕ)) [∀ i, IsProbabilityMeasure (ρ i)]
    (hmean : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)) (ρ i))
    (D : Ω → (Fin 2 × ℕ → ℝ × (ℕ × ℕ))) (hD : Measurable D)
    (hlaw : Measure.map D P =
      Measure.infinitePi (fun p : Fin 2 × ℕ => (expMeasure 1).prod (ρ p.1)))
    (hpos : ∀ w p, 0 < (D w p).1) (z₀ : ℕ × ℕ) :
    IsTwoTypeBranching rate ρ P (fun t w =>
      twoTypeKurtzPath z₀ rate (fun r i => (D w (r, i)).1) (fun r i => (D w (r, i)).2) t) ∧
    ∀ w, twoTypeKurtzPath z₀ rate (fun r i => (D w (r, i)).1) (fun r i => (D w (r, i)).2) 0
      = z₀ ∧
    ∀ᵐ w ∂P, ∀ u : ℝ≥0, ∃ j, (u : ℝ≥0∞) < (twoTypeKurtzState z₀ rate
      (fun r i => (D w (r, i)).1) (fun r i => (D w (r, i)).2) j).time := by sorry
