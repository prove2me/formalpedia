-- Prove2me | Theorems.hex_84.hex_e6.Thm_Kyprianou_Ch10_Levy_laplace_identity
-- name    : Kyprianou.Ch10.Levy.laplace_identity
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T05:20:17.203376+00:00
-- url     : https://prove2.me/theorems/84e656a8-f3b7-516f-9a20-1f32d7c58120
-- title:
--   Un-killed Laplace identity for the repackaged spectrally positive Levy process
-- statement:
--   Let $T$ be a branching mechanism parameter set and let $\nu$ be the embedded jump measure on $\mathbb{R}$ obtained by pushing $T.jumps$ forward along the inclusion $\mathbb{R}_{\ge 0} \hookrightarrow \mathbb{R}$, assumed to be a L\u00e9vy measure, with mirror $\nu^{-}$ also a L\u00e9vy measure and $\nu$ supported on $[0, \infty)$. Let $X$ be a process on a probability space whose marginals have the L\u00e9vy--Khintchine characteristic function with triple $(\mathrm{drift}, \sigma^2, \nu)$, $\sigma^2 = T.\mathrm{gaussianVariance}$ (the B1$'$ process), and let $Y$ be its all-$\omega$ cadlag modification (C2), agreeing with $X$ almost surely at each fixed time. Let $X_p$ be the repackaged `PositiveJumpPaths` on $\Omega_0 \times \mathbb{R}$ (C4) with path $t \mapsto y + Y_t$ and law $x \mapsto P.\mathrm{map}(\omega \mapsto (\omega, x))$. Then for every $x$, $t \ge 0$ and $\theta \ge 0$, the Laplace transform of the shifted path under the law $x$ equals $\exp(t \cdot \psi_0(\theta))$ with $\psi_0(\theta) = \psi_T(\theta) + \mathrm{killing}$:\n\n$$\int^{-} \mathrm{ofReal}(e^{-\theta(X_p.\mathrm{path}\, t - x)})\, dX_p.\mathrm{law}\, x = \mathrm{ofReal}(e^{t(\psi_T(\theta) + \mathrm{killing})}).$$\n\nThe $x$-shift cancels since $X_p.\mathrm{path}\, t - x = Y_t$ under the law $x$; the identity then follows from the mirrored mgf theorem F2$'$ (`mirror_mgf_sqrt`) and the triplet-Laplace identity F3 (`tripletLaplace_eq_psi0`). This is the Laplace conjunct of the L\u00e9vy--Khintchine existence theorem for spectrally positive L\u00e9vy processes in Kyprianou Chapter 10, in exactly the target's shape.\n\n**Formalization Note** The conclusion is the target theorem's second conjunct verbatim (same lintegral, same `ofReal`, same exponent $\psi_0$). The process $X$ is the B1$'$ sum `Xgauss + Xlarge + Xsmall`; $\psi$ is `Kyprianou.Ch10.Mechanism.psi`; the mirrored mgf is `Kyprianou.Ch10.Levy.mirror_mgf_sqrt` and the Laplace algebra is `Kyprianou.Ch10.Levy.tripletLaplace_eq_psi0`.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes with Applications, Chapter 10; Ch10 Build 5 scope (SCOPE.md Block F, F4), Levy-Khintchine existence; F2-prime (mirror_mgf_sqrt), F-algebra (tripletLaplace_eq_psi0), Block C (cadlag_modification, positiveJumpPaths_mk).

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Levy.laplace_identity
    (T : Kyprianou.Ch10.Mechanism.Parameters)
    (hν : ProbabilityTheory.IsLevyMeasure (T.jumps.map ((↑) : ℝ≥0 → ℝ)))
    (hνm : ProbabilityTheory.IsLevyMeasure
      ((T.jumps.map ((↑) : ℝ≥0 → ℝ)).map Neg.neg))
    (hνIio : (T.jumps.map ((↑) : ℝ≥0 → ℝ)) (Set.Iio 0) = 0)
    {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω₀ → ℝ)
    (hX : ∀ t, AEMeasurable (X t) P)
    (hChar : ∀ (t : ℝ≥0) (ξ : ℝ),
      charFun (P.map (X t)) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          Kyprianou.Ch01.levyTripleExponent
            ⟨T.drift, T.gaussianVariance, T.jumps.map ((↑) : ℝ≥0 → ℝ), hν⟩ ξ))
    (σ : ℝ) (hσ : σ ^ 2 = (T.gaussianVariance : ℝ))
    (Y : ℝ≥0 → Ω₀ → ℝ)
    (hYmeas : ∀ t, Measurable (Y t))
    (hYae : ∀ t, Y t =ᵐ[P] X t)
    (Xp : Kyprianou.Ch10.Levy.PositiveJumpPaths (Ω₀ × ℝ))
    (hpath : Xp.path = fun t p => p.2 + Y t p.1)
    (hlaw : Xp.law = fun x => P.map fun ω => (ω, x))
    (x : ℝ) (t θ : Kyprianou.Ch10.Time) :
    (∫⁻ ω, ENNReal.ofReal
        (Real.exp (-((θ : ℝ) * (Xp.path t ω - x)))) ∂ Xp.law x) =
      ENNReal.ofReal
        (Real.exp ((t : ℝ) *
          (Kyprianou.Ch10.Mechanism.psi T θ + (T.killing : ℝ)))) := by
  sorry
