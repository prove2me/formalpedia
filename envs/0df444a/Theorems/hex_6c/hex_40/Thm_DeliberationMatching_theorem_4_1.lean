-- Prove2me | Theorems.hex_6c.hex_40.Thm_DeliberationMatching_theorem_4_1
-- name    : DeliberationMatching.theorem_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:31:53.794042+00:00
-- url     : https://prove2.me/theorems/6c40f7e5-4223-5540-bdda-99d5fcc51ff8
-- title:
--   Theorem 4.1 — with $\lambda=1/2$, $w=1$, two-candidate distortion at most 2
-- statement:
--   Let $\lambda=1/2$ and $w=1$. For every finite electorate, consistent pseudometric, deliberation-tie resolution and choice of maximum matchings, and every pair of distinct candidates $A,B$: if $A$ wins the comparison, $f(AB;1)\ge1/2$ (equivalently $|AB|+W_A\ge|BA|+W_B$), then $SC(A)\le2\,SC(B)$. On a two-candidate instance $f(AB;1)\ge1/2$ is exactly $A\in\mathrm{WUS}_{1/2}$, so the protocol's distortion is at most 2.
--
--   Differences from the source:
--   - generalization: any two-candidate instance → any finite candidate set; the hypothesis concerns only the comparison of A and B; reason: with C = {A, B} there is no third candidate and A ∈ WUS_{1/2} iff f(AB; 1) ≥ 1/2, so the Lean statement specializes to the source
--   - reading: the protocol with the Copeland rule; A is the winner → f(AB; 1) ≥ 1/2, i.e. score(AB) ≥ score(BA); reason: p. 8 (PDF 10): 'A is the winner if score(AB) ⩾ score(BA)'
--   - encoding: a latent metric space containing voters and candidates as points → a pseudometric on V ⊕ C (distinct voters or candidates may be at distance 0); reason: the paper's instances co-locate voters and candidates; a metric space of points is exactly a pseudometric on the labels
--   - encoding: distortion ratio SC(winner)/SC(optimum) → SC(A) ≤ ρ·SC(B) for every candidate B; reason: division-free form of the same bound; avoids x/0 when SC(B) = 0
--   - encoding: a finite set of n voters → a finite nonempty voter type ([Nonempty V], n ≥ 1); reason: with n = 0 the scores (|ΨΥ| + w·W_ΨΥ)/n and f are undefined (0/0); the condition excludes only that undefined case
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Theorem 4.1, p. 9 (PDF 11)

import Mathlib
import Definitions.hex_52.hex_c5.Def_DeliberationMatching_Protocol

set_option autoImplicit false

namespace DeliberationMatching

open PctDistortion

/-- **Theorem 4.1** (arXiv:2511.00986v2, p. 9): with `λ = 0.5` and `w = 1` (the Copeland rule),
the deliberation-via-matching protocol has distortion at most `2` on two candidates. If `A` wins
the comparison with `B` — `f(AB; 1) ≥ 1/2`, i.e. `|AB| + W_A ≥ |BA| + W_B` — then
`SC(A) ≤ 2 · SC(B)`, for every consistent pseudometric, every deliberation-tie resolution and every
maximum matching between `AB` and `BA`. Stated for an arbitrary finite candidate set; only `A`
and `B` enter. -/
theorem theorem_4_1 {V C : Type} [Fintype V] [Nonempty V] [Fintype C]
    (E : Election V C) (D : V ⊕ C → V ⊕ C → ℝ) (hD : IsPseudometric D) (hcons : Consistent E D)
    (out : V → V → C → C → Prop) (hout : IsDeliberationOutcome D out)
    (Mt : C → C → Finset (V × V)) (hMt : IsMatchingSystem E Mt)
    (A B : C) (hAB : A ≠ B) (hwin : 1 / 2 ≤ protocolWeight E out Mt 1 A B) :
    socialCost D A ≤ 2 * socialCost D B := by sorry

end DeliberationMatching
