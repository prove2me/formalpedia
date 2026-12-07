-- Prove2me | Theorems.hex_ad.hex_25.Thm_Kyprianou_Ch10_Levy_tripletLaplace_eq_psi0
-- name    : Kyprianou.Ch10.Levy.tripletLaplace_eq_psi0
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T01:08:25.097499+00:00
-- url     : https://prove2.me/theorems/ad25556a-1e33-585f-9763-be08c23bc045
-- title:
--   Triplet Laplace exponent equals the un-killed branching mechanism
-- statement:
--   Let $T$ be a branching mechanism parameter set with killing rate, drift, Gaussian variance and a jump measure on $\mathbb{R}_{\ge 0}$, and let $\nu$ be the embedded jump measure on $\mathbb{R}$ obtained by pushing $T.jumps$ forward along the inclusion $\mathbb{R}_{\ge 0} \hookrightarrow \mathbb{R}$. Write $\nu^{-}$ for the mirror of $\nu$ under negation, and let $\sigma$ be a real number with $\sigma^2$ equal to the Gaussian variance of $T$. Then for every $\theta \ge 0$, the triplet Laplace exponent of the mirrored triple equals the un-killed branching mechanism $\psi_0(\theta) = \psi_T(\theta) + \mathrm{killing}$:
--
--   $$\mathrm{tripletLaplace}(\mathrm{drift}, \sigma, \nu^{-}, \theta) = \psi_T(\theta) + \mathrm{killing}.$$
--
--   The identity holds with no drift shift and no finite-first-moment hypothesis: under the substitution $x = -z$ the truncation $1_{x > -1}$ in the triplet Laplace exponent becomes exactly the truncation $1_{z < 1}$ in the branching mechanism's jump integrand. This is the Laplace-algebra step of the L\u00e9vy--Khintchine existence theorem for spectrally positive L\u00e9vy processes in Kyprianou Chapter 10.
--
--   **Formalization Note** The embedded measure is $\nu = T.jumps.map((\uparrow) : \mathbb{R}_{\ge 0} \to \mathbb{R})$ and $\nu^{-} = \nu.map(\mathrm{Neg.neg})$; $\psi_T$ is $Kyprianou.Ch10.Mechanism.psi$ and $\mathrm{tripletLaplace}$ is $Kyprianou.Ch08.tripletLaplace$.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes with Applications, Chapter 10; Ch10 Build 5 scope (SCOPE.md Block F, F3), Levy-Khintchine existence.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory Set
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Levy.tripletLaplace_eq_psi0 (T : Kyprianou.Ch10.Mechanism.Parameters) (σ : ℝ) (hσ : σ ^ 2 = (T.gaussianVariance : ℝ)) (θ : ℝ≥0) : Kyprianou.Ch08.tripletLaplace T.drift σ ((T.jumps.map ((↑) : ℝ≥0 → ℝ)).map Neg.neg) (θ : ℝ) = Kyprianou.Ch10.Mechanism.psi T θ + (T.killing : ℝ) := by sorry
