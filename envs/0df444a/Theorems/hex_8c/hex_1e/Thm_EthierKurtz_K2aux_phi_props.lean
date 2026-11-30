-- Prove2me | Theorems.hex_8c.hex_1e.Thm_EthierKurtz_K2aux_phi_props
-- name    : EthierKurtz.K2aux.phi_props
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:31:23.873465+00:00
-- url     : https://prove2.me/theorems/8c1e2922-7c46-4939-9ad9-bb792611e111
-- title:
--   Measurability and boundedness of the stopped generator functional
-- statement:
--   Let $X$ be an adapted càdlàg process in $\mathbb R^d$, $\theta$ a stopping time, $s\le t$, and $f\in C^2(\mathbb R^d)$ with $|f|\le C_0$. Let $G=\tfrac12\sum_{ij}a_{ij}\partial_{ij}+b\cdot\nabla$ for continuous $a,b$, and assume $|Gf|\le G_0$. Then the random variable
--
--   $$
--   \Phi=f(X_{t\wedge\theta})-f(X_{s\wedge\theta})-\int_s^t Gf\big(X_{u\wedge\theta}\big)\,du
--   $$
--
--   is measurable, and it satisfies $|\Phi|\le 2C_0+(t-s)G_0$ pointwise.
--
--   $\Phi$ is the increment of the stopped martingale-problem functional, and these properties allow it to be integrated against bounded test functions.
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

theorem phi_props {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ha : Continuous a)
    (hb : Continuous b) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f)
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hXad : ∀ t, Measurable[ℱ t] (X t)) (hXpath : HasCadlagPaths X)
    (θ : Ω → WithTop ℝ≥0) (hθ : IsStoppingTime ℱ θ) (s t : ℝ≥0) (hst : s ≤ t)
    (C0 G : ℝ) (hC0 : ∀ z, |f z| ≤ C0) (hG : ∀ z, |diffusionMatrixOperator a b f z| ≤ G) :
    Measurable (fun w => f (stoppedProcess X θ t w) - f (stoppedProcess X θ s w) -
        ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f
          (stoppedProcess X θ u.toNNReal w)) ∧
    ∀ w, |f (stoppedProcess X θ t w) - f (stoppedProcess X θ s w) -
        ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f
          (stoppedProcess X θ u.toNNReal w)| ≤ 2 * C0 + ((t : ℝ) - s) * G := by sorry
