-- Prove2me | Theorems.hex_67.hex_b6.Thm_CalibMechDesign_proposition_5
-- name    : CalibMechDesign.proposition_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:53:54.343389+00:00
-- url     : https://prove2.me/theorems/67b65af1-f96f-51ba-9f86-c67926bfca1d
-- title:
--   Proposition 5 — no gap in regular auctions: W_cal = W_My
-- statement:
--   In the auction model of Section 4.3, suppose that for all $i$, $F_i$ is Myerson regular, and that for all $i,j$, $\theta\in[0,1]^N$ and $\omega\in\mathbb R^{2N}_+$, $w_i(\theta,\omega)$ and $w_i(\theta,\omega)-w_j(\theta,\omega)$ are nondecreasing in $\theta_i$ on $[0,1]$ (as implied by $w_{i\theta_i}\ge0$ and $w_{i\theta_i}\ge w_{j\theta_i}$). Then the optimal calibrated payoff equals the optimal Myersonian payoff: $W_{\rm cal}=W_{\rm My}$.
--
--   Differences from the source:
--   - generalization: w_{iθi}(θ,ω) ≥ 0 and w_{iθi}(θ,ω) ≥ w_{jθi}(θ,ω) (derivatives, footnote 29) → θ_i ↦ w_i(θ,ω) and θ_i ↦ w_i(θ,ω) − w_j(θ,ω) nondecreasing on [0,1] for θ ∈ [0,1]^N, ω ∈ ℝ^{2N}_+; reason: the proof (PDF 62) uses only these monotonicities; differentiable w satisfying the printed derivative conditions satisfy them (mean value theorem), so the statement specializes to the source
--   - reading: Suppose that (i) for all i, F_i is Myerson regular, and ... → a single block of hypotheses; reason: the printed '(i)' has no '(ii)'; typo
--   - reading: F_i Myerson regular → f_i > 0 on [0,1] and θ − (1 − F_i(θ))/f_i(θ) nondecreasing on [0,1]; reason: the virtual value is defined only where f_i > 0
--   - reading: W_My = max_{q ∈ Q_My} ∫ E_µ0[J] f(θ) dθ → W_My is the optimal payoff over Myersonian mechanisms (Bayesian IC and IR on average over ω and θ_{-i}); reason: the displayed formula is the paper's representation of that optimum ('standard arguments', PDF 27)
--   - encoding: allocation lotteries and the prior µ0 on ℝ^{2N}_+ → allocation probabilities q with Σ q_i ≤ 1 and mean transfers; ω_i, ω_0i and w_i integrable; posterior means of (ω_i, ω_0i) given the signal; reason: payoffs are linear in (q,t) and in ω; integrability is needed for the payoffs to be defined
--   - encoding: optimal values → sSup in EReal over admissible (measurable, integrable) mechanisms; reason: definedness; no supremum changes
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2, Proposition 5, p. 26 (PDF 27)

import Mathlib
import Definitions.hex_8b.hex_a0.Def_CalibMechDesign_Auction

namespace CalibMechDesign

open Set

/-- **Proposition 5** (No gap in regular auctions; Doval and Smolin, Calibrated Mechanism Design,
arXiv:2512.17858v2, Proposition 5, p. 26 (PDF 27)). Suppose that for all `i`, `F_i` is Myerson
regular, and for all `i, j, θ, ω`, `w_{iθ_i}(θ,ω) ≥ 0` and `w_{iθ_i}(θ,ω) ≥ w_{jθ_i}(θ,ω)`.
Then `W_cal = W_My`.

**Formalization Note.** The derivative conditions are used through what they imply (proof,
PDF 62): for every `i`, `θ_{-i} ∈ [0,1]^{N-1}` and `ω ∈ ℝ^{2N}_+`, `θ_i ↦ w_i(θ,ω)` and
`θ_i ↦ w_i(θ,ω) − w_j(θ,ω)` are nondecreasing on `[0,1]`; this covers every differentiable `w`
satisfying the printed conditions (mean value theorem). Myerson regularity includes `f_i > 0` on
`[0,1]`, where the virtual value is defined. The prior on `ω` is arbitrary with integrable `ω_i`,
`ω_0i`, and `w_i` is integrable, so that every payoff is defined. -/
theorem proposition_5 {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Auction ι)
    (hP : P.Standing) (hreg : ∀ i, P.MyersonRegular i)
    (hw : ∀ i (θ : ι → ℝ) (ω : ι → ℝ × ℝ), (∀ j, θ j ∈ Icc (0 : ℝ) 1) →
      (∀ k, 0 ≤ (ω k).1 ∧ 0 ≤ (ω k).2) →
      MonotoneOn (fun x => P.w i (Function.update θ i x) ω) (Icc 0 1))
    (hwij : ∀ i j (θ : ι → ℝ) (ω : ι → ℝ × ℝ), (∀ k, θ k ∈ Icc (0 : ℝ) 1) →
      (∀ k, 0 ≤ (ω k).1 ∧ 0 ≤ (ω k).2) →
      MonotoneOn (fun x => P.w i (Function.update θ i x) ω - P.w j (Function.update θ i x) ω)
        (Icc 0 1)) :
    P.Wcal = P.WMy := by sorry

end CalibMechDesign
