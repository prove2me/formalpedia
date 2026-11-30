-- Prove2me | Theorems.hex_94.hex_b4.Thm_EthierKurtz_K2aux_int_bound_jump
-- name    : EthierKurtz.K2aux.int_bound_jump
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T20:02:32.154273+00:00
-- url     : https://prove2.me/theorems/94b480db-5272-4898-9f96-998733d6e404
-- title:
--   Integral bound with one non-measurable jump functional
-- statement:
--   Let $P$ be a probability measure on $\Omega$, let $g$ be an a.e. strongly measurable real function, and let $J:\Omega\to[0,\infty]$ be an arbitrary, possibly non-measurable, function whose lower integral is finite: $\int^{*}J\,dP<\infty$ in the sense of the Lebesgue lower integral `∫⁻`. If $c_0,c\ge0$ and
--
--   $$
--   |g(\omega)|\le c_0+c\,J(\omega)\qquad\text{for all }\omega,
--   $$
--
--   then $g$ is integrable and
--
--   $$
--   \int|g|\,dP\le c_0+c\int J\,dP .
--   $$
--
--   This lemma bounds expectations by expected maximal jumps. Suprema of jumps over uncountably many times need not be measurable, so measurability is assumed only for $g$.
-- source:
--   Ethier & Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Chapter 7, Theorem 4.1 (proof of the localized generator identity, pp. 354-356)

import Mathlib
import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_46.hex_83.Def_EthierKurtz_expectedStoppedMaxJump
import Definitions.hex_8a.hex_3e.Def_EthierKurtz_diffusionDiscrepancy
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_3e.hex_bb.Def_EthierKurtz_K2grid

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

theorem int_bound_jump {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → ℝ}
    (hg : AEStronglyMeasurable g P) (J : Ω → ℝ≥0∞) (hJ : ∫⁻ w, J w ∂P ≠ ∞) (c0 c : ℝ)
    (hc0 : 0 ≤ c0) (hc : 0 ≤ c) (hle : ∀ w, |g w| ≤ c0 + c * (J w).toReal) :
    Integrable g P ∧ ∫ w, |g w| ∂P ≤ c0 + c * (∫⁻ w, J w ∂P).toReal := by sorry
