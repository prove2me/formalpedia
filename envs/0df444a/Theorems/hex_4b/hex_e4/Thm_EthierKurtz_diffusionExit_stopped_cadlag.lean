-- Prove2me | Theorems.hex_4b.hex_e4.Thm_EthierKurtz_diffusionExit_stopped_cadlag
-- name    : EthierKurtz.diffusionExit_stopped_cadlag
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:56:57.83526+00:00
-- url     : https://prove2.me/theorems/4be4bd79-9e17-49bd-9f6c-cdf4dc55e60e
-- title:
--   Regularity of a càdlàg process stopped at its localization exit time
-- statement:
--   Let $X$ be a process on $(\Omega,\mathcal F)$ with values in $\mathbb R^d$. Assume every $X(t)$ is measurable and every path is càdlàg: right-continuous, with a finite left limit at each $t>0$. For $r\in\mathbb R$ let
--
--   $$
--   \tau^r=\inf\{t\ge0:\ |X(t)|\ge r\ \text{ or }\ (t>0\text{ and }|X(t-)|\ge r)\}\in[0,\infty],
--   $$
--
--   with $\inf\emptyset=\infty$. Then the stopped process $X^r(t)=X(t\wedge\tau^r)$ satisfies:
--
--   1. every $X^r(t)$ is measurable;
--   2. every path of $X^r$ is càdlàg.
--
--   This is the basic regularity of the localized processes used throughout Ethier–Kurtz, Chapter 7, Section 4.
--
--   **Formalization Note** The stopped process is Mathlib's `stoppedProcess` at the exit time `diffusionExit X r`, which takes values in `WithTop ℝ≥0`.
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley, 1986, Chapter 7, Section 4 (localization times before (4.3)); Chapter 2, Section 2 (stopped processes)

import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_7b.hex_37.Def_EthierKurtz_IsContinuousDiffusionLaw

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace EthierKurtz

/-- (I) stopped process at the exit time: measurable and càdlàg. -/
theorem diffusionExit_stopped_cadlag {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hXmeas : ∀ t, Measurable (X t))
    (hXpath : HasCadlagPaths X) (r : ℝ) :
    (∀ t, Measurable (stoppedProcess X (diffusionExit X r) t)) ∧
    HasCadlagPaths (stoppedProcess X (diffusionExit X r)) := by sorry
