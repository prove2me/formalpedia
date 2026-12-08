-- Prove2me | Theorems.hex_7a.hex_34.Thm_DynPrincipalAgent_HJB_ito_integral_version
-- name    : DynPrincipalAgent.HJB.ito_integral_version
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:00:51.708296+00:00
-- url     : https://prove2.me/theorems/7a34c007-d0fb-5600-aa00-60461da7c9f9
-- title:
--   Adapted versions of Itô integrals are Itô integrals
-- statement:
--   Let $\mathbb F$ be a filtration, $W$ a process and $J$ the Itô integral $J_u=\int_0^u H\,dW$ on $[0,T]$ with respect to $\mathbb F$ (the $L^2$ construction from simple integrands). Let $J'$ be an $\mathbb F$-adapted process such that for every $s\in[0,T]$,
--   $$
--   J'_s=J_s\qquad\text{almost surely.}
--   $$
--   Then $J'$ is also the Itô integral of $H$ with respect to $\mathbb F$.
--
--   The Itô integral is defined only up to versions. Any adapted modification may be used, for instance a continuous version, or a version that has been modified on a null set to be exactly constant on an interval where the integrand vanishes. The paper uses this freedom when it chooses continuous versions of $\int Z\,dB$ for its concatenated contracts.
-- source:
--   Itô integral as an L² limit of elementary integrals is defined up to modification; see e.g. Karatzas–Shreve, Brownian Motion and Stochastic Calculus, §3.2; used in J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Section 2.3 (continuous versions of ∫Z dB in (2.14)).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem ito_integral_version {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {W H J J' : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral 𝓕 P T W H J) (hJ' : StronglyAdapted 𝓕 J')
    (hver : ∀ s ≤ T, J' s =ᵐ[P] J s) : IsItoIntegral 𝓕 P T W H J' := by sorry
end DynPrincipalAgent.HJB
