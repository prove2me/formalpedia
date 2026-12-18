-- Prove2me | Theorems.hex_bf.hex_54.Thm_CalibMechDesign_theorem_1
-- name    : CalibMechDesign.theorem_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:53:13.122867+00:00
-- url     : https://prove2.me/theorems/bf54d963-d353-54ab-bab1-54f8810d6684
-- title:
--   Theorem 1 — under private values φfull is an optimal calibrated mechanism
-- statement:
--   Under private values ($u_i(a_i,\theta_i,\omega)=u_i(a_i,\theta_i)$ for every agent), with any number $N$ of agents, types conditionally independent given the state, and any designer payoff $w:A\times\Theta\times\Omega\to\mathbb R$: a mechanism $\varphi_{\rm full}$ exists — for every $(\omega,\varepsilon)$, $\varphi_{\rm full}(\cdot,\omega,\varepsilon):\Theta\to\Delta(A)$ is a designer-optimal direct mechanism among those that are incentive compatible and individually rational (interim, under $f_{-i}(\cdot\mid\omega)$, for every agent and type) when it is common knowledge that the state is $\omega$ — and every such $\varphi_{\rm full}$ is an IC and IR calibrated mechanism whose designer payoff $E[w(\varphi_{\rm full}(\theta,\omega,\varepsilon),\theta,\omega)]$ is at least that of every IC and IR calibrated mechanism. Hence the designer's payoff under the optimal calibrated mechanism equals the payoff from $\varphi_{\rm full}$.
--
--   Differences from the source:
--   - reading: the designer's payoff under the optimal calibrated mechanism is the payoff of φfull → φfull exists, and every φfull belongs to M_cal and attains the supremum of E[w(φ)] over φ ∈ M_cal; reason: the paper's φfull presupposes that the state-wise optimum exists (finite linear program; the constant mechanism a∅ is feasible), so existence is stated as part of the conclusion; 'same payoff' is attainment of the optimal calibrated value
--   - reading: IC and IR direct mechanism when it is common knowledge that the state is ω → interim Bayesian IC and IR under f_{-i}(·|ω), for every agent and every type; reason: the constraint set S*_IC/IR,i of the proof (PDF 39)
--   - reading: IC(θ,s*) and IR(θ,s*) for every signal s* on the support of π_φ, conditioning on (θ,s*) → for almost every signal (every state of positive prior and Lebesgue-a.e. ε), conditioning through a measurable posterior map T (disintegration of µ0 ⊗ λ along the signal, as in Appendix B); reason: conditional expectations given a continuous signal are defined only almost everywhere; for a calibrated structure with finite support this is every signal in the support
--   - encoding: constraints stated with the posterior belief ∝ µ(ω) f(θ|ω) → constraints multiplied by the nonnegative normalizing constant; a type with probability zero given the signal or belief is unconstrained; reason: its posterior is undefined (Bayes' rule with a zero denominator); no other instance changes
--   - encoding: Δ(Ω), Δ(A), ε ~ U[0,1] → points of stdSimplex (finite sets) with the subspace Borel σ-algebra; ε ∈ unitInterval with Lebesgue measure volume; reason: Lean convention; same objects
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2, Theorem 1, p. 11 (PDF 12)

import Mathlib
import Definitions.hex_38.hex_e0.Def_CalibMechDesign_MultiAgent

namespace CalibMechDesign

/-- **Theorem 1** (Private values; Doval and Smolin, Calibrated Mechanism Design,
arXiv:2512.17858v2, Theorem 1, p. 11 (PDF 12)). Under private values, the designer's payoff under
the optimal calibrated mechanism is the same payoff he would obtain by choosing `φfull`, where
`φfull(·,ω,ε)` is the designer-optimal IC and IR direct mechanism when it is common knowledge that
the state is `ω`.

Formally: a mechanism `φfull` exists; and every such `φfull` belongs to `M_cal` and attains the
optimal calibrated payoff, `E[w(φ)] ≤ E[w(φfull)]` for every `φ ∈ M_cal`.

**Formalization Note.** `N` agents (any finite `ι`), types possibly correlated through the state,
designer payoff `w : A × Θ × Ω → ℝ` arbitrary. "IC and IR when it is common knowledge that the
state is `ω`" is interim Bayesian IC and IR under `f_{-i}(·|ω)` for every agent and type
(PDF 39). Existence of `φfull` is part of the conclusion (finite linear program, the constant
mechanism `a∅` is feasible). -/
theorem theorem_1 {ι Ω : Type*} {Θ A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (M : MAModel ι Ω Θ A) (w : (∀ i, A i) → (∀ i, Θ i) → Ω → ℝ) (hpv : PrivateValues M) :
    (∃ φfull, IsPhiFull M w φfull) ∧
      ∀ φfull, IsPhiFull M w φfull → CalibICIRN M φfull ∧
        ∀ φ, IsMechanismN φ → CalibICIRN M φ → calibValueN M w φ ≤ calibValueN M w φfull := by sorry

end CalibMechDesign
