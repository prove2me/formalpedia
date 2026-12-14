-- Prove2me | Theorems.hex_4b.hex_18.Thm_OpCharQT_lemma_15
-- name    : OpCharQT.lemma_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:22.289871+00:00
-- url     : https://prove2.me/theorems/4b18f9e6-e8bd-5978-9e33-770d0396f2a9
-- title:
--   Lemma 15: characterization of the regular representation by $\dim\ge|G|$, trivial multiplicity $1$, $\chi\ge0$
-- statement:
--   Let $G$ be a finite group, $\Bbbk=\mathbb R$ or $\mathbb C$, and $\varphi$ a finite-dimensional representation of $G$ over $\Bbbk$ with character $\chi(g)=\mathrm{tr}\,\varphi(g)$. Then $\varphi$ is isomorphic to the (left) regular representation $\Bbbk[G]$ if and only if
--
--   1. $\dim\varphi\ge|G|$,
--   2. the trivial representation has multiplicity $1$ in $\varphi$, i.e. the subspace of vectors fixed by every $\varphi(g)$ is one-dimensional, and
--   3. the character $\chi$ is non-negative (real and $\ge0$ at every $g$).
--
--   Applied to $G=\mathbb Z_2^2$ and the representation $\varphi$ of Theorem 13, it identifies $\varphi$ with the regular representation; it also applies to $\mathbb Z_d^2$ in the qudit case.
--
--   Differences from the source:
--   - generalization: representations over ℂ (ℂ[G]) → representations over ℝ or ℂ (RCLike); reason: the representation φ of Theorem 13 is real; the complex case is included
--   - reading: "the trivial rep has multiplicity 1 in the irrep decomposition"; "φ is the regular representation" → the invariant subspace has dimension 1; φ is isomorphic to the left regular representation; reason: the multiplicity of the trivial representation is the dimension of the invariants; representations are considered up to isomorphism
-- source:
--   Dmello, Xu, Renou, Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694v2, Lemma 15, p. 9

import Mathlib

set_option autoImplicit false

namespace OpCharQT

/-- Lemma 15 (arXiv:2610.03694v2, p. 9), over `𝕜 = ℝ` or `ℂ`. A finite-dimensional representation
`φ` of a finite group `G` is isomorphic to the (left) regular representation `𝕜[G]` iff
(1) `dim φ ≥ |G|`, (2) the trivial representation has multiplicity 1 (the invariant subspace is
one-dimensional) and (3) the character `χ(g) = tr φ(g)` is real and non-negative. -/
theorem lemma_15 {𝕜 : Type*} [RCLike 𝕜] {G : Type*} [Group G] [Fintype G]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (φ : Representation 𝕜 G V) :
    Nonempty (Representation.Equiv φ (Representation.leftRegular 𝕜 G)) ↔
      (Fintype.card G ≤ Module.finrank 𝕜 V ∧ Module.finrank 𝕜 φ.invariants = 1 ∧
        ∀ g : G, RCLike.im (LinearMap.trace 𝕜 V (φ g)) = 0 ∧
          0 ≤ RCLike.re (LinearMap.trace 𝕜 V (φ g))) := by sorry

end OpCharQT
