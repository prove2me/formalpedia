-- Prove2me | Theorems.hex_ac.hex_c9.Thm_IsGalois_exists_restrictNormalHom_eq_of_mem_inertia_of_pow_prime_pow_eq_one
-- name    : IsGalois.exists_restrictNormalHom_eq_of_mem_inertia_of_pow_prime_pow_eq_one
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:00:08.814132+00:00
-- url     : https://prove2.me/theorems/acc9e81d-252b-52f6-b4b4-1a380bce62b2
-- title:
--   Absolute wild inertia maps onto wild inertia at every finite Galois layer (Dedekind base, algebraically closed residue field of characteristic $p$)
-- statement:
--   Let $k$ be an algebraically closed field of characteristic $p > 0$, let $A$ be a Dedekind domain that is a $k$-algebra, $K = \operatorname{Frac} A$, and let $\Omega / K$ be a Galois extension (possibly infinite). Let $B$ be the integral closure of $A$ in $\Omega$ and $Q \subset B$ a prime ideal such that $\mathfrak p = Q \cap A$ is nonzero with residue field $k$, i.e. every $a \in A$ is congruent modulo $\mathfrak p$ to an element of $k$.
--
--   For a finite Galois subextension $K \subseteq L \subseteq \Omega$ let $B_L$ be the integral closure of $A$ in $L$, $Q_L = Q \cap B_L$, let
--   $$I_L = \{\tau \in \mathrm{Gal}(L/K) : \tau(x) - x \in Q_L \text{ for all } x \in B_L\}$$
--   be the inertia group of $Q_L$, and let $W_L \subseteq I_L$ be the set of elements of $I_L$ of $p$-power order (the wild inertia group of $Q_L$: since the residue field is algebraically closed, it is the first lower ramification group $G_1$, the unique Sylow $p$-subgroup of $I_L$).
--
--   Then for every finite Galois $L/K$ inside $\Omega$ and every $\tau \in W_L$ there is $\sigma \in \mathrm{Gal}(\Omega/K)$ with $\sigma|_L = \tau$ such that $\sigma|_{L'} \in W_{L'}$ for every finite Galois $L'/K$ inside $\Omega$.
--
--   Equivalently: the absolute wild inertia group $P_Q = \bigcap_{L'} \mathrm{res}_{L'}^{-1}(W_{L'}) \subseteq \mathrm{Gal}(\Omega/K)$ of $Q$ (a pro-$p$ group) maps onto the wild inertia group $W_L$ of every finite Galois layer $L$.
--
--   **Formalization Note**: $B_L$ is `integralClosure A L` and $Q_L$ is the preimage of $Q$ under the inclusion `(L.val.restrictScalars A).mapIntegralClosure : integralClosure A L →ₐ[A] integralClosure A Ω`; $I_L$ is Mathlib's `Ideal.inertia` for the action of `L ≃ₐ[K] L` on `integralClosure A L`; restriction is `AlgEquiv.restrictNormalHom`. The residue-field hypothesis is `∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q ∩ A`, and $\mathfrak p \ne 0$ is `Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥`. The characteristic hypothesis `CharP k p` is what makes $W_L$ the wild inertia group.
-- source:
--   J.-P. Serre, Local Fields, Ch. IV, Sections 1-2 (ramification groups; G_1 is the Sylow p-subgroup of the inertia group when the residue field is perfect) and Ch. I, Section 7 (decomposition and inertia groups in towers); lemma ABS-WILD (S4-AbsWild, exists_pw0_rst) of the Ramanujan-Petersson formalization

import Mathlib

set_option autoImplicit false

theorem IsGalois.exists_restrictNormalHom_eq_of_mem_inertia_of_pow_prime_pow_eq_one
    {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]
    (k : Type) [Field k] [IsAlgClosed k] [Algebra k A] (p : ℕ) [Fact p.Prime] [CharP k p]
    (Q : Ideal (integralClosure A Ω)) [Q.IsPrime]
    (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
    (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
    (L : FiniteGaloisIntermediateField K Ω) (τ : L ≃ₐ[K] L)
    (hτ : τ ∈ (Q.comap (L.val.restrictScalars A).mapIntegralClosure).inertia (L ≃ₐ[K] L))
    (hτp : ∃ b : ℕ, τ ^ (p ^ b) = 1) :
    ∃ σ : Ω ≃ₐ[K] Ω, AlgEquiv.restrictNormalHom L σ = τ ∧
      ∀ L' : FiniteGaloisIntermediateField K Ω,
        AlgEquiv.restrictNormalHom L' σ ∈
            (Q.comap (L'.val.restrictScalars A).mapIntegralClosure).inertia (L' ≃ₐ[K] L') ∧
          ∃ b : ℕ, AlgEquiv.restrictNormalHom L' σ ^ (p ^ b) = 1 := by
  sorry
