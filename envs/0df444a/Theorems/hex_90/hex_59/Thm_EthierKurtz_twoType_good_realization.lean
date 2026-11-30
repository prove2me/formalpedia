-- Prove2me | Theorems.hex_90.hex_59.Thm_EthierKurtz_twoType_good_realization
-- name    : EthierKurtz.twoType_good_realization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T11:43:17.772032+00:00
-- url     : https://prove2.me/theorems/9059aaed-9d62-4f1d-9522-1e5e0cf42aa5
-- title:
--   A coupled realization of the critical two-type branching limit
-- statement:
--   Assume the hypotheses of Theorem 2.1 of Ethier–Kurtz, Ch. 9: rates $\lambda_0,\lambda_1>0$; offspring laws $\rho_0,\rho_1$ on $\mathbb N^2$ with finite third moments and mean matrix $m$ with all entries positive; $B_{ij}=\lambda_i(m_{ij}-\delta_{ij})$ with $B\nu=0$ for some $\nu$ with positive entries and $B\mu=-\eta\mu$ with $\eta>0$, $\mu_0\mu_1<0$; and initial densities $z\in[0,\infty)^2$. Let $\alpha_{r,i,j}=\int(v_i\cdot(k-e_r))(v_j\cdot(k-e_r))\rho_r(dk)$ with $v_0=\nu$, $v_1=\mu$, $d=\nu_0\mu_1-\mu_0\nu_1$, and
--
--   $$
--   a_{ij}=\frac{\lambda_0\mu_1\alpha_{0,i,j}-\lambda_1\mu_0\alpha_{1,i,j}}{d}.
--   $$
--
--   Then there is one probability space carrying, for every $n$, a two-type branching process $Z_n$ (a solution of the martingale problem for the replacement generator) started at $(\lfloor (n+1)z_0\rfloor,\lfloor (n+1)z_1\rfloor)$, and a continuous process $V$ solving the martingale problem for
--
--   $$
--   Af(x,w)=\frac{x}{2}\big(a_{11}f_{xx}+2a_{12}f_{xw}+a_{22}f_{ww}\big)
--   $$
--
--   started at $(\nu\cdot z,\mu\cdot z)$, with $V_1\ge0$ almost surely, such that almost surely, with $N=n+1$, $X_n(t)=\nu\cdot Z_n(Nt)/N$, $Y_n(t)=\mu\cdot Z_n(Nt)/N$, $W_n(t)=Y_n(t)+\int_0^tN\eta Y_n(s)ds$:
--
--   1. $(X_n,W_n)\to V$ uniformly on compact time intervals;
--   2. $Y_n(t)-Y_n(0)e^{-N\eta t}\to0$ uniformly on compact time intervals.
--
--   This is the almost-sure (Skorokhod-type) form of the convergence in Theorem 2.1 on a single, explicitly coupled realization; combined with uniqueness in law of the branching martingale problem it yields the theorem for arbitrary realizations.
-- source:
--   Ethier & Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), https://doi.org/10.1002/9780470316658, Ch. 9 §2 Thm 2.1 (pp. 392–393), eqs. (2.4)–(2.7); realization via Ch. 6 random time changes.

import Definitions.hex_02.hex_47.Def_EthierKurtz_IsTwoTypeBranching
import Definitions.hex_74.hex_b8.Def_EthierKurtz_twoTypeMode
import Definitions.hex_7b.hex_37.Def_EthierKurtz_IsContinuousDiffusionLaw

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators ContDiff

namespace EthierKurtz
/-- A single probability space carrying, for every `n`, a two-type critical branching process
with the prescribed initial state, together with a continuous diffusion `V`, such that almost
surely the scaled slow mode and compensated fast mode converge to `V` uniformly on compacts and
the fast mode collapses onto its exponential initial layer uniformly on compacts. -/
theorem twoType_good_realization
    (rate : Fin 2 → ℝ) (hrate : ∀ i, 0 < rate i)
    (ρ : Fin 2 → Measure (ℕ × ℕ)) [∀ i, IsProbabilityMeasure (ρ i)]
    (hthird : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)^3) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)^3) (ρ i))
    (m : Matrix (Fin 2) (Fin 2) ℝ)
    (hm : ∀ i, m i 0 = ∫ k, (k.1 : ℝ) ∂ρ i)
    (hm' : ∀ i, m i 1 = ∫ k, (k.2 : ℝ) ∂ρ i)
    (hmpos : ∀ i j, 0 < m i j)
    (ν μ : Fin 2 → ℝ) (η : ℝ) (hη : 0 < η)
    (hνpos : ∀ i, 0 < ν i) (hμsign : μ 0 * μ 1 < 0)
    (hν : ∀ i, ∑ j : Fin 2, rate i * (m i j - if i = j then 1 else 0) * ν j = 0)
    (hμ : ∀ i, ∑ j : Fin 2, rate i * (m i j - if i = j then 1 else 0) * μ j = -η * μ i)
    (z : Fin 2 → ℝ≥0) :
    let v := fun i : Fin 2 => if i = 0 then ν else μ
    let α := fun (r i j : Fin 2) => ∫ k : ℕ × ℕ,
      (v i 0 * ((k.1 : ℝ) - if r = 0 then 1 else 0) +
        v i 1 * ((k.2 : ℝ) - if r = 1 then 1 else 0)) *
      (v j 0 * ((k.1 : ℝ) - if r = 0 then 1 else 0) +
        v j 1 * ((k.2 : ℝ) - if r = 1 then 1 else 0)) ∂ρ r
    let d := ν 0 * μ 1 - μ 0 * ν 1
    let a := fun i j => (rate 0 * μ 1 * α 0 i j - rate 1 * μ 0 * α 1 i j) / d
    let initial : EuclideanSpace ℝ (Fin 2) :=
      (ν 0 * z 0 + ν 1 * z 1) • EuclideanSpace.single 0 1 +
      (μ 0 * z 0 + μ 1 * z 1) • EuclideanSpace.single 1 1
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : ℕ → ℝ≥0 → Ω → ℕ × ℕ)
      (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧
      (∀ n, IsTwoTypeBranching rate ρ P (Z n)) ∧
      (∀ n w, Z n 0 w =
        (⌊((n + 1 : ℕ) : ℝ≥0) * z 0⌋₊, ⌊((n + 1 : ℕ) : ℝ≥0) * z 1⌋₊)) ∧
      IsContinuousDiffusionLaw (fun x i j => x 0 * a i j) (fun _ => 0)
        (Measure.dirac initial) P V ∧
      (∀ᵐ w ∂P, ∀ t, 0 ≤ V t w 0) ∧
      (∀ᵐ w ∂P, ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T →
        ‖(twoTypeMode ν n (Z n) t w • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (twoTypeMode μ n (Z n) t w +
            ∫ s in (0 : ℝ)..(t : ℝ), (n + 1 : ℕ) * η * twoTypeMode μ n (Z n) s.toNNReal w) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) - V t w‖ < ε) ∧
      (∀ᵐ w ∂P, ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T →
        |twoTypeMode μ n (Z n) t w -
          twoTypeMode μ n (Z n) 0 w * Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))| < ε) := by sorry
