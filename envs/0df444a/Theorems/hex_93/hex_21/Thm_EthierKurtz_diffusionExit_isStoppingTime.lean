-- Prove2me | Theorems.hex_93.hex_21.Thm_EthierKurtz_diffusionExit_isStoppingTime
-- name    : EthierKurtz.diffusionExit_isStoppingTime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:45:50.351996+00:00
-- url     : https://prove2.me/theorems/932138ba-4285-5dfb-b45c-1223a7ecd80f
-- title:
--   Exit times of adapted càdlàg processes are stopping times
-- statement:
--   Let $(\mathcal F_t)_{t\ge0}$ be a filtration on $(\Omega,\mathcal F)$, not assumed right-continuous. Let $X=(X_t)_{t\ge0}$ be an $\mathbb R^d$-valued process such that each $X_t$ is $\mathcal F_t$-measurable and every path is càdlàg. For $r\in\mathbb R$ let
--
--   $$\tau_r=\inf\{t\ge0:\ |X_t|\ge r\ \text{ or }\ (t>0 \text{ and } |X_{t-}|\ge r)\}\qquad(\inf\emptyset=\infty)$$
--
--   be the exit time from the open ball of radius $r$, counting both values and left limits. Then $\tau_r$ is an $(\mathcal F_t)$-stopping time, that is, $\{\tau_r\le t\}\in\mathcal F_t$ for every $t\ge0$.
--
--   Including left limits in the definition of $\tau_r$ is what makes this exit time a genuine stopping time of the natural filtration: the event $\{t<\tau_r\}$ is determined by the values of $X$ at countably many times in $[0,t]$. This is the localization step of the Ethier–Kurtz diffusion approximation theorem.
--
--   **Formalization Note** $\tau_r$ is the platform definition `EthierKurtz.diffusionExit X r`, with values in `WithTop ℝ≥0`.
-- source:
--   Ethier–Kurtz, Markov Processes: Characterization and Convergence (1986), Chapter 7, Section 4, proof of Theorem 4.1 (the localizing times τ_n^r of (4.7)); cf. Chapter 2, Proposition 1.5 for hitting times

import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz

/-- The exit time of an adapted càdlàg process from an open ball (counting both values and
left limits) is a stopping time of the filtration, without any right-continuity of the
filtration. -/
theorem diffusionExit_isStoppingTime {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : ∀ t, Measurable[ℱ t] (X t)) (hXpath : HasCadlagPaths X) (r : ℝ) :
    IsStoppingTime ℱ (diffusionExit X r) := by sorry
