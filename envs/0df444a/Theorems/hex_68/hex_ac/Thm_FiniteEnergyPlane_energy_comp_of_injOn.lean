-- Prove2me | Theorems.hex_68.hex_ac.Thm_FiniteEnergyPlane_energy_comp_of_injOn
-- name    : FiniteEnergyPlane.energy_comp_of_injOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T13:36:36.064693+00:00
-- url     : https://prove2.me/theorems/68ac0081-5b50-53d9-b382-d9e2a21325eb
-- title:
--   Hofer energy and dλ-energy are invariant under injective holomorphic changes of variables
-- statement:
--   Let $u:\mathbb{C}\to\mathbb{R}^{2n+2}$, let $W\subseteq\mathbb{C}$ be measurable, and let $f:\mathbb{C}\to\mathbb{C}$ be complex differentiable at every point of $W$ and injective on $W$. Assume $a\circ u$ and $\operatorname{pr}\circ u$ are differentiable at every point of $f(W)$, where $a$ is the $\mathbb{R}$-coordinate of the symplectization and $\operatorname{pr}$ the radial projection onto $S=H^{-1}(1)$. Then
--   $$E_W(u\circ f)=E_{f(W)}(u),\qquad \int_W (u\circ f)^*d\lambda=\int_{f(W)}u^*d\lambda ,$$
--   where $E_U(v)=\sup_{\varphi\in\Sigma}\int_U v^*d(\varphi(a)\lambda)$ is Hofer's energy on $U$.
--
--   Role: transferring finite-energy hypotheses between conformally equivalent domains, e.g. the disk and the upper half-plane.
--
--   **Formalization Note** Hofer's energy is `energy H W _` and the $d\lambda$-energy is `dlambdaEnergy H W _`; both are `ℝ≥0∞`-valued integrals of the positive parts of the densities. No hypothesis on $H$ and no holomorphicity of $u$ is needed.
-- source:
--   Standard (change of variables); used toward H. Hofer, Invent. Math. 114 (1993), Section 3.3

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hofer's energy and the `dλ`-energy are invariant under holomorphic changes of variables. Let
`W ⊆ ℂ` be measurable and let `f : ℂ → ℂ` be complex differentiable at every point of `W` and
injective on `W`. If `aCoord H ∘ u` and `proj H ∘ u` are differentiable at every point of `f '' W`,
then the energy and the `dλ`-energy of `u ∘ f` on `W` equal those of `u` on `f '' W`. -/
theorem energy_comp_of_injOn {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (f : ℂ → ℂ) (W : Set ℂ)
    (hW : MeasurableSet W) (hf : ∀ z ∈ W, DifferentiableAt ℂ f z) (hinj : Set.InjOn f W)
    (ha : ∀ z ∈ W, DifferentiableAt ℝ (fun y => aCoord H (u y)) (f z))
    (hp : ∀ z ∈ W, DifferentiableAt ℝ (fun y => proj H (u y)) (f z)) :
    energy H W (fun z => u (f z)) = energy H (f '' W) u ∧
      dlambdaEnergy H W (fun z => u (f z)) = dlambdaEnergy H (f '' W) u := by
  sorry

end FiniteEnergyPlane
