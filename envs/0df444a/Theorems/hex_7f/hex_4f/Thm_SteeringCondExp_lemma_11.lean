-- Prove2me | Theorems.hex_7f.hex_4f.Thm_SteeringCondExp_lemma_11
-- name    : SteeringCondExp.lemma_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:36:22.311532+00:00
-- url     : https://prove2.me/theorems/7f4f1504-6756-51ef-a775-2e2d066923c5
-- title:
--   Lemma 11 — factorization of projections through the relative commutant
-- statement:
--   Let $N\subset M$ be von Neumann algebras and $q\in N$, $p\in M$ projections with $p\le q$, and suppose $a\mapsto pap$ is injective and multiplicative on $qNq$. Then $p=qe$ for a projection $e\in N'\cap M$; moreover, if $q$ has central cover $1$ in $N$, then the central cover of $p$ in $eN$ is $e$ and the central cover of $e$ in $N$ is $1$.
--
--   Differences from the source:
--   - encoding: von Neumann algebras pBp, Ap, pMp, eN, eMe on the subspace pH (eH) → the sets {pxp}, {ap}, {ea} of operators on H with unit p (e); reason: canonical identification of B(pH) with pB(H)p; no instance changes
--   - reading: "Then p = qe for some projection e ∈ N′ ∩ M. Moreover, if q has central cover 1 in N, then the central cover of p in eN is e, …" → one e satisfying p = qe and, when q has central cover 1, the two central-cover conclusions; reason: the "moreover" refers to the e of the first sentence, which the proof constructs; for another e with qe = p the cover conclusions can fail off the central cover of q in N′ ∩ M
-- source:
--   arXiv:2608.10783v1, Lemma 11, p. 15 (PDF page 15)

import Mathlib
import Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators

open scoped InnerProductSpace ComplexOrder

namespace SteeringCondExp

/-- Lemma 11 (arXiv:2608.10783v1, p. 15): let `N ⊂ M` be von Neumann algebras and `q ∈ N`,
`p ∈ M` projections with `p ≤ q`, such that `a ↦ pap` is injective and multiplicative on `qNq`.
Then `p = qe` for some projection `e ∈ N′ ∩ M`; moreover, if `q` has central cover `1` in `N`,
then (for this `e`) the central cover of `p` in `eN` is `e` and the central cover of `e` in `N`
is `1`. -/
theorem lemma_11 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (N M : VonNeumannAlgebra H) (hNM : N ≤ M) (q p : H →L[ℂ] H) (hqN : q ∈ N)
    (hq : IsStarProjection q) (hpM : p ∈ M) (hp : IsStarProjection p) (hpq : q * p = p)
    (hmul : ∀ a ∈ cornerSet q N, ∀ b ∈ cornerSet q N, p * (a * b) * p = (p * a * p) * (p * b * p))
    (hinj : ∀ a ∈ cornerSet q N, ∀ b ∈ cornerSet q N, p * a * p = p * b * p → a = b) :
    ∃ e : H →L[ℂ] H, e ∈ N.commutant ∧ e ∈ M ∧ IsStarProjection e ∧ p = q * e ∧
      (IsCentralCover (N : Set (H →L[ℂ] H)) q 1 →
        IsCentralCover (leftCut e N) p e ∧ IsCentralCover (N : Set (H →L[ℂ] H)) e 1) := by sorry

end SteeringCondExp
