-- Prove2me | Theorems.hex_94.hex_2b.Thm_MounirSy_PowerBasisLimits
-- name    : MounirSy.PowerBasisLimits
-- status  : Proved
-- author  : @NeedMoCompute
-- created : 2026-12-19T14:34:03.809425+00:00
-- url     : https://prove2.me/theorems/942b9043-1d02-5f6c-9361-ffd97dd4dc17
-- title:
--   Fixed-multiplicity basis limits in powers of finite abelian groups (Li–Yip, Question 2)
-- statement:
--   For fixed $g\ge1$, let $\nu_g(X)$ and $\eta_g(X)$ be the least sizes of subsets of $X$ representing every target at least $g$ times as an ordered sum and difference, respectively. When $G$ is a nontrivial finite abelian group of square order, both ratios
--
--   $$
--   \frac{\nu_g(G^n)}{\sqrt{g|G|^n}},\qquad \frac{\eta_g(G^n)}{\sqrt{g|G|^n}}
--   $$
--
--   converge as $n$ increases. This gives the additive analogue requested in [Li and Yip, Section 5, Question 2](https://arxiv.org/pdf/2509.24034#page=16) throughout their Theorem 1.8 class and for every other nontrivial square order. For every nontrivial finite abelian group, each ratio converges along each parity. The values of the limits and agreement between parities at nonsquare orders remain outside the result.
--
--   In the Lean statement false selects sums and true selects differences.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/v1.6.0/results/016-power-bases/PowerBases.lean#L758-L794

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Order.LiminfLimsup

open Finset Filter
open scoped Topology

theorem MounirSy.PowerBasisLimits :
    ∀ (g : ℕ) (G : Type) [AddCommGroup G] [Finite G], 0 < g → 2 ≤ Nat.card G →
    let r (d : Bool) {X : Type} [AddCommGroup X] (A : Finset X) (x : X) : ℕ := by
      classical
      exact ((A ×ˢ A).filter fun p => (if d then p.1-p.2 else p.1+p.2) = x).card
    let m (d : Bool) (n : ℕ) := sInf {k : ℕ | ∃ A : Finset (Fin n → G),
      (∀ x, g ≤ r d A x) ∧ A.card = k}
    let F (d : Bool) (n : ℕ) := (m d n : ℝ) / Real.sqrt ((g:ℝ)*(Nat.card G:ℝ)^n)
    ∀ d : Bool, ((∃ u : ℕ, Nat.card G = u^2) → ∃ c : ℝ, Tendsto (F d) atTop (𝓝 c)) ∧
      (∀ b : ℕ, ∃ c : ℝ, Tendsto (fun n => F d (2*n+b)) atTop (𝓝 c)) := by sorry
