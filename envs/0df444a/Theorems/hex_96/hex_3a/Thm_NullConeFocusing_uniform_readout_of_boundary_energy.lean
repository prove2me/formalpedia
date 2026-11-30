-- Prove2me | Theorems.hex_96.hex_3a.Thm_NullConeFocusing_uniform_readout_of_boundary_energy
-- name    : NullConeFocusing.uniform_readout_of_boundary_energy
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T08:13:26.67595+00:00
-- url     : https://prove2.me/theorems/963a5976-9b29-4c9f-adf6-6f68f08268a6
-- title:
--   A finite coordinate readout from a uniform boundary energy estimate
-- statement:
--   Let $A_i$ be continuous complex-valued linear functionals on a complex inner-product space $H$. On a dense set of $x\in H$, suppose $W(x)=\sum_i |A_i x|^2$ exists and is at least $a\|x\|^2$, and suppose every finite weighted sum $\sum_{i\in T}c_i|A_i x|^2$ is at most $E\|x\|^2$. Fix a finite set $S$ such that $c_i\geq\Lambda$ outside $S$, with $\Lambda>0$ and $E/\Lambda<a$. The joint readout $Rx=(A_i x)_{i\in S}$ then satisfies
--
--   $$
--   0<a-E/\Lambda,\qquad \|Rx\|^2\geq(a-E/\Lambda)\|x\|^2\quad\text{for all }x\in H.
--   $$
--
--   This conditional analytic bound is motivated by the dense open preparations in Eq. (5.20) of Chandrasekaran’s null-cone analysis. It supplies a finite-readout input to estimates for Gaussian preparation cuts.
-- source:
--   Original Prove2Me UniformFocusing result motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Eq. (5.20), https://arxiv.org/html/2611.34924v1#S5.E20.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

theorem NullConeFocusing.uniform_readout_of_boundary_energy {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Finset I) (A : I → H →L[ℂ] ℂ)
    (costs : I → ℝ) (prepared : Set H) (dense : Dense prepared)
    {a E Λ : ℝ} (hΛ : 0 < Λ) (gap : E / Λ < a) (outside : ∀ i ∉ S, Λ ≤ costs i)
    (physical : ∀ x ∈ prepared, ∃ W : ℝ, HasSum (fun i => ‖A i x‖^2) W ∧
      a * ‖x‖^2 ≤ W ∧ ∀ T : Finset I, ∑ i ∈ T, costs i * ‖A i x‖^2 ≤ E * ‖x‖^2) :
    let R : H →L[ℂ] EuclideanSpace ℂ S :=
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : S => ℂ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : S => A i.val)
    0 < a - E / Λ ∧ ∀ x : H, (a - E/Λ) * ‖x‖^2 ≤ ‖R x‖^2 := by sorry
