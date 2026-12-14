-- Prove2me | Theorems.hex_66.hex_54.Thm_BBAbelianDecomp_lemma_5_5
-- name    : BBAbelianDecomp.lemma_5_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:05.275373+00:00
-- url     : https://prove2.me/theorems/66542412-0700-5b54-bb42-c6dbcd7bb641
-- title:
--   Lemma 5.5 — $P^\perp\to L^*/\mathbb Z^m$ is surjective; uniform maps to uniform
-- statement:
--   Let $P\le\mathcal G=H^-\times\mathbb Z^m$ and $L=\{t:(0,t)\in P\}$ be as above. The projection $\pi_2:P^\perp\to L^*/\mathbb Z^m$, $(\eta,v)\mapsto v$, onto the lattice component is a surjective homomorphism. Consequently, if $(\eta,v)$ is uniform on $P^\perp$, then $v$ is uniform on $L^*/\mathbb Z^m$.
--
--   The lemma shows that the lattice components of the joint samples are uniform dual classes, as Lemma 4.3 requires.
--
--   **Formalization Note** The homomorphism property is stated in three parts: $P^\perp$ is closed under addition, $\pi_2$ is additive, and $\pi_2$ maps into and onto $L^*/\mathbb Z^m$. Uniformity is stated as: for every $v_0$, the fraction of $P^\perp$ lying over $v_0$ is $1/|L^*/\mathbb Z^m|$, and $P^\perp$ is finite.
--
--   Differences from the source:
--   - generalization: the Section 5.1 setup: coefficients α_{j,i}, β_{j,l} ∈ [0, 2^{2n}) and the threshold N_i ≤ B < M_i → arbitrary integer coefficients and arbitrary valid decompositions H_k = H^− ⊕ H^+ (no threshold); reason: the lemma does not use the range of the coefficients or the threshold; the source setup is a special case
--   - encoding: L = {t ∈ ℤ^m : (0, t) ∈ P} → L = ker Φ (S.L); reason: the two sets are equal (Lemma 5.3, first clause)
--   - encoding: π₂ : P^⊥ → L*/ℤ^m is a surjective homomorphism; uniform pushes to uniform → closure of P^⊥ under addition, additivity, image and surjectivity of π₂, finiteness of P^⊥ and equal fibre proportions; reason: the same statement for subsets of the label group
-- source:
--   Luo, Li, Le Gall, Improved Quantum Algorithms for Black-Box Abelian Group Decomposition, arXiv:2609.36480v2, Lemma 5.5, p. 43 (PDF 43)

import Mathlib
import Definitions.hex_30.hex_d1.Def_BBAbelianDecomp_Extension

namespace BBAbelianDecomp

/-- arXiv:2609.36480v2, Lemma 5.5, p. 43 (PDF 43). In the extension setup, the projection
`π₂ : P^⊥ → L*/ℤ^m`, `(η, v) ↦ v`, is a well-defined surjective homomorphism (`P^⊥` is closed under
addition and `π₂` maps it into `L*/ℤ^m` and onto it); consequently, if `(η, v)` is uniform on the
finite set `P^⊥`, then `v` is uniform on `L*/ℤ^m`. -/
theorem lemma_5_5 (G : Type*) [AddCommGroup G] [Finite G] (S : ExtSetup G) (hS : S.Valid) :
    (∀ c ∈ S.Pperp, c.2 ∈ dualClasses S.L) ∧
      (∀ c ∈ S.Pperp, ∀ c' ∈ S.Pperp, c + c' ∈ S.Pperp ∧ (c + c').2 = c.2 + c'.2) ∧
      (∀ v ∈ dualClasses S.L, ∃ η : S.Cyc, (η, v) ∈ S.Pperp) ∧
      S.Pperp.Finite ∧
      ∀ v₀ ∈ dualClasses S.L,
        ((S.Pperp ∩ {c | c.2 = v₀}).ncard : ℝ) / (S.Pperp.ncard : ℝ) =
          1 / ((dualClasses S.L).ncard : ℝ) := by sorry

end BBAbelianDecomp
