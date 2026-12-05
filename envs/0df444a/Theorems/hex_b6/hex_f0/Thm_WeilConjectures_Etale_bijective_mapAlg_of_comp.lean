-- Prove2me | Theorems.hex_b6.hex_f0.Thm_WeilConjectures_Etale_bijective_mapAlg_of_comp
-- name    : WeilConjectures.Etale.bijective_mapAlg_of_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:10.004093+00:00
-- url     : https://prove2.me/theorems/b6f0be78-c85f-5de3-8f1c-b1f7e31653c8
-- title:
--   Residue field maps are bijective when the target field is reached by fractions
-- statement:
--   Let $S\to T$, $\varphi:T\to K$ with kernel $Q$ over $q$. If every element of $K$ is a fraction $\varphi(a)/\varphi(b)$ of images of elements of $S$, the induced map of residue fields $\kappa(q)\to\kappa(Q)$ is bijective.
-- source:
--   Auxiliary lemma of this formalization (commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open TensorProduct
universe u v w
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.Etale.bijective_mapAlg_of_comp {S T K : Type*} [CommRing S] [CommRing T] [Field K] [Algebra S T]
    (φ : T →+* K) (q : Ideal S) [q.IsPrime] (Q : Ideal T) [Q.IsPrime] [Q.LiesOver q]
    (hQ : RingHom.ker φ = Q)
    (hsurj : ∀ y : K, ∃ a b : S, φ (algebraMap S T b) ≠ 0 ∧
      y * φ (algebraMap S T b) = φ (algebraMap S T a)) :
    Function.Bijective (Ideal.ResidueField.mapₐ q Q (Algebra.ofId S T) (Q.over_def q)) := by sorry
