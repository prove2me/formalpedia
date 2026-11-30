-- Prove2me | Theorems.hex_86.hex_2c.Thm_ProcessingNetworks_FluidStability_fluid_stability_scaled_buffer_contents_tendsto_zero
-- name    : ProcessingNetworks.FluidStability.fluid_stability_scaled_buffer_contents_tendsto_zero
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T12:30:22.110354+00:00
-- url     : https://prove2.me/theorems/862c63fe-37aa-5ede-9f8c-46e02c621f73
-- title:
--   Pathwise drainage from fluid-limit stability, equation (6.59)
-- statement:
--   Suppose the fluid limit of a stochastic processing network is stable and that the mean service times are positive. Write $|x|$ for the initial buffer count and $Z^x$ for the buffer process starting from state $x$. There is a time parameter $h>0$ for which
--   $$
--   \lim_{|x|\to\infty} |x|^{-1}\,|Z^x(|x|h,\omega)|=0
--   $$
--   at every sample point $\omega$ satisfying the arrival and processing strong laws and the negligible scaled maximum condition (6.38). This is the pathwise drainage step in the proof of Theorem 6.2.
-- source:
--   J. G. Dai and J. M. Harrison, Processing Networks, p. 121, equation (6.59) in the proof of Theorem 6.2, https://spnbook.org/book/dhbook.pdf

import Definitions.hex_02.hex_79.Def_ProcessingNetworks_FluidStability_FluidLimitStable
import Definitions.hex_85.hex_0e.Def_ProcessingNetworks_FluidStability_SPNProcessFamily
import Mathlib
import Theorems.hex_b1.hex_23.Thm_ProcessingNetworks_FluidStability_fluid_limit_compactness

namespace ProcessingNetworks.FluidStability

open MeasureTheory ProbabilityTheory Filter Topology ProcessingNetworks.Stability

/-- Dai–Harrison (6.59). At every sample point satisfying the strong laws in Chapter 6,
fluid-limit stability forces the scaled buffer count to tend to zero as the initial size grows. -/
theorem fluid_stability_scaled_buffer_contents_tendsto_zero
    {Xstate : Type*} [Countable Xstate] {Ω : Type*} [MeasureSpace Ω] {I J K : ℕ}
    {N : ℝ → Ω → Fin J → ℕ} {Z : ℝ → Ω → Fin I → ℕ}
    {Mrep : MarkovRepresentation Xstate I J N Z} {sd : SPNData I J K}
    {dat : FluidEquationData I J K} {E : Fin I → ℝ → Ω → ℕ} {v : Fin J → ℕ → Ω → ℝ}
    {φ : Fin J → ℕ → Ω → Fin I → ℕ} (fam : SPNProcessFamily Mrep sd dat E v φ)
    (hm : ∀ j, 0 < dat.m j) (hfl : FluidLimitStable fam) :
    ∃ h : ℝ, 0 < h ∧ ∀ ω : Ω,
      (∀ i, Monotone fun t => E i t ω) →
      (∀ i, Tendsto (fun t : ℝ => (E i t ω : ℝ) / t) atTop (nhds (dat.lam i))) →
      (∀ j, Tendsto (fun n : ℕ => (∑ ℓ ∈ Finset.range n, v j ℓ ω) / n) atTop (nhds (dat.m j))) →
      (∀ j i, Tendsto (fun n : ℕ => (∑ ℓ ∈ Finset.range n, (φ j ℓ ω i : ℝ)) / n)
        atTop (nhds (dat.Γ i j))) →
      (∀ j, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ⨆ ℓ ∈ Finset.range n, v j ℓ ω) atTop (nhds 0)) →
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x, R ≤ spnSize Mrep x →
        (spnSize Mrep x)⁻¹ * ∑ i, (fam.Zx x (spnSize Mrep x * h) ω i : ℝ) < ε := by sorry

end ProcessingNetworks.FluidStability
