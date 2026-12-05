-- Prove2me | Theorems.hex_7a.hex_81.Thm_WeilConjectures_Etale_isUnramifiedAt_integralClosure_of_algEquiv
-- name    : WeilConjectures.Etale.isUnramifiedAt_integralClosure_of_algEquiv
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:51.188969+00:00
-- url     : https://prove2.me/theorems/7a812774-f186-58e6-8763-fb727633a2d8
-- title:
--   Unramifiedness of an integral closure through a comparison isomorphism
-- statement:
--   Let $W$ be the integral closure of $O$ in $P$, $\iota:P\cong T$ over $O$, $S\to T$ injective with every element of $T$ integral over $O$ coming from $S$, $S$ formally unramified over $O$, $f:B_A\to W$ and $M\subseteq B_A$ multiplicative with $\iota\circ f$ factoring through $S$, $M$ invertible in $S$, and every $y\in S$ made integral over $O$ by some $s\in M$. Then $W$ is unramified over $O$ at every prime $Q$ avoiding $f(M)$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.11 (tag 0307): integral closure commutes with localization, p. 77. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem WeilConjectures.Etale.isUnramifiedAt_integralClosure_of_algEquiv
    {O P S T BA : Type*} [CommRing O] [CommRing P] [CommRing S] [CommRing T] [CommRing BA]
    [Algebra O P] [Algebra O S] [Algebra O T] [Algebra S T] [IsScalarTower O S T]
    [Algebra BA S] (hj : Function.Injective (algebraMap S T))
    (ι : P ≃ₐ[O] T)
    (hint : ∀ x : T, IsIntegral O x → ∃ s : S, algebraMap S T s = x)
    (f : BA →+* integralClosure O P) (M : Submonoid BA)
    (hf : ∀ b, ι (f b) = algebraMap S T (algebraMap BA S b))
    (hunit : ∀ s ∈ M, IsUnit (algebraMap BA S s))
    (hloc : ∀ y : S, ∃ s ∈ M, IsIntegral O (algebraMap S T (algebraMap BA S s * y)))
    [Algebra.FormallyUnramified O S]
    (Q : Ideal (integralClosure O P)) [Q.IsPrime] (hQ : ∀ s ∈ M, f s ∉ Q) :
    Algebra.IsUnramifiedAt O Q := by sorry
