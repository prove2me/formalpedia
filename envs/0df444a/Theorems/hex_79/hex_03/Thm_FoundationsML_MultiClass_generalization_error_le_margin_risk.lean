-- Prove2me | Theorems.hex_79.hex_03.Thm_FoundationsML_MultiClass_generalization_error_le_margin_risk
-- name    : FoundationsML.MultiClass.generalization_error_le_margin_risk
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:23:10.05537+00:00
-- url     : https://prove2.me/theorems/7903f5bb-cc34-40a5-9a4f-93655046b8f7
-- title:
--   $R(h)\le\mathbb E[\Phi_\rho(\rho_h)]$ and properties of $\Phi_\rho$
-- statement:
--   These are the properties of the margin loss $\Phi_\rho$ used in the proof of the multi-class margin bound (Theorem 9.2).
--
--   Fix $\rho>0$ and let $\Phi_\rho$ be the margin loss: $\Phi_\rho(u)=1$ for $u\le 0$, $\Phi_\rho(u)=1-u/\rho$ for $0\le u\le\rho$, and $\Phi_\rho(u)=0$ for $u\ge\rho$. Let $D$ be a probability distribution on $\mathcal X$, let $f:\mathcal X\to\mathcal Y$ be the target labeling, and let $h:\mathcal X\times\mathcal Y\to\mathbb R$ be a scoring function whose margin $x\mapsto\rho_h(x,f(x))$ is measurable. Then:
--
--   1. $1_{u\le 0}\le\Phi_\rho(u)\le 1$ for every $u\in\mathbb R$;
--   2. $\Phi_\rho$ is $\tfrac1\rho$-Lipschitz: $|\Phi_\rho(s)-\Phi_\rho(t)|\le\tfrac1\rho|s-t|$;
--   3. the generalization error is bounded by the expected margin loss:
--   $$
--   R(h)=\Pr_{x\sim D}\bigl[\rho_h(x,f(x))\le 0\bigr]\le\mathbb E_{x\sim D}\bigl[\Phi_\rho(\rho_h(x,f(x)))\bigr].
--   $$
--
--   Part 3 is the step "since $1_{u\le 0}\le\Phi_\rho(u)$, the generalization error $R(h)$ is a lower bound on the left-hand side". Part 2 is the hypothesis of Talagrand's lemma that gives $\mathfrak R_m(\widetilde{\mathcal H})\le\frac1\rho\mathfrak R_m(\widetilde H)$.
--
--   **Formalization Note.** $R(h)$ is the platform's `GeneralizationError` and $\rho_h$ its `MarginFunction`. The measurability hypothesis makes the event $\{\rho_h\le 0\}$ measurable, so $R(h)$ is an honest probability.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, p. 217 (PDF p. 234), proof of Theorem 9.2: 'Since 1_{u<=0} <= Phi_rho(u) for all u, the generalization error R(h) is a lower bound on the left-hand side' and 'Phi_rho is a 1/rho-Lipschitz function'; margin loss Definition 5.5.

import Definitions.hex_5a.hex_e4.Def_FoundationsML_MultiClass_GeneralizationError_v2
import Definitions.hex_d6.hex_82.Def_FoundationsML_MultiClass_MarginLossFunction

open MeasureTheory

namespace FoundationsML.MultiClass
theorem generalization_error_le_margin_risk {X Y : Type*} [MeasurableSpace X]
    (D : Measure X) [IsProbabilityMeasure D] (ρ : ℝ) (hρ : 0 < ρ)
    (f : X → Y) (h : X × Y → ℝ)
    (hmeas : Measurable fun x => MarginFunction h x (f x)) :
    (∀ u : ℝ, (if u ≤ 0 then (1 : ℝ) else 0) ≤ MarginLossFunction ρ u ∧
      MarginLossFunction ρ u ≤ 1) ∧
    (∀ s t : ℝ, |MarginLossFunction ρ s - MarginLossFunction ρ t| ≤ (1 / ρ) * |s - t|) ∧
    GeneralizationError D f h ≤ ∫ x, MarginLossFunction ρ (MarginFunction h x (f x)) ∂D := by
  sorry

end FoundationsML.MultiClass
