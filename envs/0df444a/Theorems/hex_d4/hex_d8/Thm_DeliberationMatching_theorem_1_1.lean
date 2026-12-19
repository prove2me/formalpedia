-- Prove2me | Theorems.hex_d4.hex_d8.Thm_DeliberationMatching_theorem_1_1
-- name    : DeliberationMatching.theorem_1_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:32:03.919319+00:00
-- url     : https://prove2.me/theorems/d4d82745-925b-5742-b422-cdb0692b1466
-- title:
--   Theorem 1.1 (Main Theorem) — with $(\lambda^*,w^*)$ the protocol has metric distortion at most 3
-- statement:
--   Let $\lambda^*=(3-\sqrt3)/2$ and $w^*=\sqrt3-1$. For every finite electorate and finite candidate set, every pseudometric consistent with the rankings, every resolution of deliberation ties and every choice of maximum matchings, every winner $A$ of the deliberation-via-matching protocol with parameters $(\lambda^*,w^*)$ — any $A\in\mathrm{WUS}_{\lambda^*}$ of the tournament $f(\cdot;w^*)$ — satisfies $SC(A)\le3\,SC(B)$ for every candidate $B$. Hence the protocol achieves metric distortion 3 for an appropriate choice of $(\lambda,w)$.
--
--   Differences from the source:
--   - reading: for an appropriate choice of (λ, w) → (λ, w) = (λ*, w*) = ((3 − √3)/2, √3 − 1); reason: Section 5.5 fixes these parameters for the proof; the bound at (λ*, w*) implies the existential
--   - reading: achieves a metric distortion of 3 → every winner, against every candidate, under every tie resolution and every choice of maximum matchings, has SC(A) ≤ 3·SC(B); reason: Section 5's opening reads it as an upper bound (the matching lower bound is the Section 5.6 result); the matching and the tie handling are arbitrary (Section 3, footnote 2)
--   - encoding: a latent metric space containing voters and candidates as points → a pseudometric on V ⊕ C (distinct voters or candidates may be at distance 0); reason: the paper's instances co-locate voters and candidates; a metric space of points is exactly a pseudometric on the labels
--   - encoding: distortion ratio SC(winner)/SC(optimum) → SC(A) ≤ ρ·SC(B) for every candidate B; reason: division-free form of the same bound; avoids x/0 when SC(B) = 0
--   - encoding: a finite set of n voters → a finite nonempty voter type ([Nonempty V], n ≥ 1); reason: with n = 0 the scores (|ΨΥ| + w·W_ΨΥ)/n and f are undefined (0/0); the condition excludes only that undefined case
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Theorem 1.1, p. 2 (PDF 4); proof in Section 5

import Mathlib
import Definitions.hex_52.hex_c5.Def_DeliberationMatching_Protocol
import Definitions.hex_91.hex_bd.Def_DeliberationMatching_OptimalParameters

set_option autoImplicit false

namespace DeliberationMatching

open PctDistortion

/-- **Theorem 1.1 (Main Theorem)** (arXiv:2511.00986v2, p. 2): the deliberation-via-matching
protocol with `(λ, w) = (λ*, w*) = ((3 − √3)/2, √3 − 1)` has metric distortion at most `3`.
For every finite electorate and candidate set, every pseudometric consistent with the rankings,
every resolution of deliberation ties, every choice of maximum matchings and every winner `A` in
`WUS_{λ*}` of the tournament `f(·; w*)`, `SC(A) ≤ 3 · SC(B)` for every candidate `B`. -/
theorem theorem_1_1 {V C : Type} [Fintype V] [Nonempty V] [Fintype C]
    (E : Election V C) (D : V ⊕ C → V ⊕ C → ℝ) (hD : IsPseudometric D) (hcons : Consistent E D)
    (out : V → V → C → C → Prop) (hout : IsDeliberationOutcome D out)
    (Mt : C → C → Finset (V × V)) (hMt : IsMatchingSystem E Mt)
    (A : C) (hA : A ∈ protocolWinners E out Mt lamStar wStar) (B : C) :
    socialCost D A ≤ 3 * socialCost D B := by sorry

end DeliberationMatching
