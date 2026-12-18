-- Prove2me | Theorems.hex_6f.hex_19.Thm_SteeringCondExp_lemma_18
-- name    : SteeringCondExp.lemma_18
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:57.26902+00:00
-- url     : https://prove2.me/theorems/6f19b03d-fa51-5ad7-aab2-3a4fd4f6fd6b
-- title:
--   Lemma 18 — $A$-steering is invariant under the cut-down by $\operatorname{supp}\omega_B$
-- statement:
--   Let $A,B$ be commuting factors on $H$, $\omega$ a normal state on $B(H)$ and $p=\operatorname{supp}(\omega_B)\in B$. Then $A$ can steer $B$ relative to $\omega$ on $H$ if and only if $Ap$ can steer $pBp$ relative to $\omega$ on $pH$.
--
--   Differences from the source:
--   - encoding: normal (ultraweakly continuous) positive functional on a von Neumann algebra → a ↦ Σ_n ⟨ξ_n, a ξ_n⟩ on the algebra, Σ_n ‖ξ_n‖² < ∞ (IsNormalPosOn); reason: standard characterization of normal positive functionals; Mathlib has no σ-weak topology; same functionals
--   - encoding: ensemble {ω_x} (finite or countably infinite index set) with Σ_x ω_x = ω → family over any countable type ι : Type with unconditional pointwise sums (HasSum) on the algebra; reason: for positive normal functionals pointwise and predual-norm convergence of the sum agree
--   - encoding: POVM Σ_x b_x = 1 → unconditional sum in the strong operator topology (Σ_x b_x v = v for all v); reason: for positive operators the paper’s sum is the strong limit of the partial sums
--   - encoding: supp φ, the smallest projection p in the algebra with φ(p) = 1 → 1 − sup{q ∈ algebra projection : φ(q) = 0}, i.e. the projection onto the orthogonal complement of the span of the ranges of those q (supp); reason: equal for normal positive functionals on a von Neumann algebra
--   - encoding: von Neumann algebras pBp, Ap, pMp, eN, eMe on the subspace pH (eH) → the sets {pxp}, {ap}, {ea} of operators on H with unit p (e); reason: canonical identification of B(pH) with pB(H)p; no instance changes
--   - encoding: "relative to ω on pH" (the compression pωp) → ω evaluated on operators x = pxp; reason: pωp(x) = ω(pxp) = ω(x) for such x
-- source:
--   arXiv:2608.10783v1, Lemma 18, p. 17 (PDF page 17)

import Mathlib
import Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators

open scoped InnerProductSpace ComplexOrder

namespace SteeringCondExp

/-- Lemma 18 (arXiv:2608.10783v1, p. 17): let `A, B` be commuting factors on `H`, `ω` a normal
state on `B(H)` and `p = supp(ω_B) ∈ B`. Then `A` can steer `B` relative to `ω` on `H` iff `Ap`
can steer `pBp` relative to `ω` on `pH`. -/
theorem lemma_18 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A B : VonNeumannAlgebra H) (hAB : A ≤ B.commutant) (hA : IsFactor A) (hB : IsFactor B)
    (ω : (H →L[ℂ] H) → ℂ) (hω : IsNormalStateOn Set.univ 1 ω) :
    CanSteer (A : Set (H →L[ℂ] H)) (B : Set (H →L[ℂ] H)) 1 ω ↔
      CanSteer (rightCut A (supp (B : Set (H →L[ℂ] H)) ω))
        (cornerSet (supp (B : Set (H →L[ℂ] H)) ω) B) (supp (B : Set (H →L[ℂ] H)) ω) ω := by sorry

end SteeringCondExp
