-- Prove2me | Theorems.hex_89.hex_a3.Thm_DeliberationMatching_lemma_6_1
-- name    : DeliberationMatching.lemma_6_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T18:03:06.600819+00:00
-- url     : https://prove2.me/theorems/89a3e432-83ac-5277-9cfd-a006720ec030
-- title:
--   Lemma 6.1 — a uniformly random maximum matching has $\min\{|AB|,|BA|\}\cdot\mathcal W_{AB}$ expected $A$-wins
-- statement:
--   For distinct candidates $A,B$ with $AB$ and $BA$ nonempty, the average over all maximum matchings $M$ between $AB$ and $BA$ of the number of pairs $(u,v)\in M$ with $D_{u,v}=1$ (deliberation favours $A$, ties for $A$) equals $\min\{|AB|,|BA|\}\cdot\mathcal W_{AB}$.
--
--   Differences from the source:
--   - encoding: expectation over a uniformly random maximum matching → average over the finite set of maximum matchings; reason: the uniform law on a finite set
--   - encoding: 𝒲_AB of Eq. (17) → the same quotient with AB and BA nonempty as hypotheses; reason: Eq. (17) divides by |AB|·|BA|; the hypotheses exclude only the undefined case
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Lemma 6.1, p. 27 (PDF 29)

import Mathlib
import Definitions.hex_9f.hex_90.Def_DeliberationMatching_FractionalScore

set_option autoImplicit false

namespace DeliberationMatching

open PctDistortion

open scoped Classical in
/-- **Lemma 6.1** (arXiv:2511.00986v2, p. 27): for a uniformly random maximum matching `M` between
`AB` and `BA`, the expected number of matched pairs whose deliberation favours `A` (`D_{u,v} = 1`)
is `min{|AB|, |BA|} · 𝒲_AB`. The expectation is the average over the (finite, nonempty) set of
maximum matchings. -/
theorem lemma_6_1 {V C : Type} [Fintype V] (E : Election V C) (D : V ⊕ C → V ⊕ C → ℝ)
    (A B : C) (hAB : A ≠ B) (hne₁ : (prefSet E A B).Nonempty) (hne₂ : (prefSet E B A).Nonempty) :
    (∑ M ∈ Finset.univ.filter (fun M : Finset (V × V) => IsMaxMatching E A B M),
        (matchedAgree D A B M : ℝ)) /
      (Finset.univ.filter (fun M : Finset (V × V) => IsMaxMatching E A B M)).card =
    min ((prefSet E A B).card : ℝ) ((prefSet E B A).card : ℝ) * fracAgree E D A B := by sorry

end DeliberationMatching
