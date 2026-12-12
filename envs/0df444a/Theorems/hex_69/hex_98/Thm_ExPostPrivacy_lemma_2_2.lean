-- Prove2me | Theorems.hex_69.hex_98.Thm_ExPostPrivacy_lemma_2_2
-- name    : ExPostPrivacy.lemma_2_2
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:04:00.270498+00:00
-- url     : https://prove2.me/theorems/6998b56c-5d3d-58a2-a4fd-674ee34ef643
-- title:
--   Lemma 2.2 — Gaussian mechanism and concentrated privacy
-- statement:
--   For a vector query with $\ell_2$ sensitivity at most $D\ge 0$, the release $N(f(x),\rho^{-1} I)$ with $\rho>0$ satisfies $(D^2\rho/2)$-zCDP.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Definition 2.5 and Lemma 2.2, p. 5

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory

namespace ExPostPrivacy

theorem lemma_2_2 {X : Type} {d : ℕ} (adj : X → X → Prop) (f : X → Vec d)
    (ρ D : ℝ) (hρ : 0 < ρ) (hD : 0 ≤ D)
    (hf : ∀ x x', adj x x' → square (f x - f x') ≤ D ^ 2) :
    let M := fun x => Measure.pi fun i : Fin d => gaussianReal (f x i) (Real.toNNReal (1 / ρ))
    ∀ x x', adj x x' → PairZ (M x) (M x') (D ^ 2 * ρ / 2) := by sorry

end ExPostPrivacy
