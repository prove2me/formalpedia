-- Prove2me | Theorems.hex_8d.hex_dc.Thm_ExPostPrivacy_whitehouse_proposition_C_1
-- name    : ExPostPrivacy.whitehouse_proposition_C_1
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:00:51.489244+00:00
-- url     : https://prove2.me/theorems/8ddc2efe-3600-537b-9753-c0985e99f140
-- title:
--   Whitehouse Proposition C.1 — Utility at a private first hit
-- statement:
--   With deterministic prices $\varepsilon_n$, weights $p_n$ summing to one, and confidence parameter $\gamma$, the probability of a finite hit whose score falls below its threshold by more than $4\Delta\log(2/(\gamma p_n))/\varepsilon_n$ is at most $\gamma$. Zero weights give infinite tolerance.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Proposition C.1, pp. 23–24

import Definitions.hex_43.hex_01.Def_ExPostPrivacy_Reduced

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem whitehouse_proposition_C_1 {X Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (M : X → Measure (ℕ → Y)) (hm : ∀ x, IsProbabilityMeasure (M x))
    (G : Trials X Y) (ν : Measure (ℕ → ℝ)) (hn : Fresh ν)
    (ε p : ℕ → ℝ) (he : ∀ n, 0 < ε n) (hfix : ∀ n y, G.price n y = ε n)
    (hp : ∀ n, 0 ≤ p n) (hsum : HasSum p 1)
    (γ : ℝ) (hg : 0 < γ) (hg' : γ < 1) (x : X) :
    G.release M ν x {y | 0 < p y.1 ∧
      G.score y.1 (y.2 y.1) x < G.threshold y.1 -
        4 * G.Δ / ε y.1 * Real.log (2 / (γ * p y.1))} ≤ ENNReal.ofReal γ := by sorry

end ExPostPrivacy
