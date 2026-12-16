-- Prove2me | Theorems.hex_72.hex_27.Thm_RamanujanPetersson_SpaceFillA_exists_frobenius_eq_of_mem_map_pi1geo
-- name    : RamanujanPetersson.SpaceFillA.exists_frobenius_eq_of_mem_map_pi1geo
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-16T18:48:31.440835+00:00
-- url     : https://prove2.me/theorems/722779fd-a9cb-5381-8680-89850e26920f
-- title:
--   Chebotarev for the affine plane over a finite field: for r large and divisible, the Frobenius elements at the points over F_{q^r} fill the geometric monodromy group
-- statement:
--   Let $p$ be a prime, $\mathbb F_q$ a finite field of characteristic $p$ with $q$ elements, and $\Omega$ an algebraically closed field of characteristic $p$. Write $\mathbb A^2 = \operatorname{Spec} \mathbb F_q[x, y]$, let $\pi_1(\mathbb A^2)$ be the étale fundamental group (with base point a geometric generic point), and let $\pi_1^{\mathrm{geo}}(\mathbb A^2) \subseteq \pi_1(\mathbb A^2)$ be the geometric fundamental group, that is the subgroup of the elements which act trivially on the algebraic closure of $\mathbb F_q$. Let $G$ be a group and
--   $$\rho : \pi_1(\mathbb A^2) \to G$$
--   a homomorphism with open kernel. **Then** there are integers $r_0$ and $N > 0$ such that for every $r \ge r_0$ which is divisible by $N$, every element $g$ of $\rho\big(\pi_1^{\mathrm{geo}}(\mathbb A^2)\big)$ is the image of a Frobenius element of degree $r$: there are a point
--   $$u \in \mathbb A^2(\mathbb F_{q^r})$$
--   and a $q^r$-power Frobenius element $F_u \in \pi_1(\mathbb A^2)$ at $u$ with $\rho(F_u) = g$.
--
--   Here points of $\mathbb A^2$ with coordinates in $\mathbb F_{q^r}$ are ring homomorphisms $u : \mathbb F_q[x, y] \to \Omega$ with $u(a)^{q^r} = u(a)$ for all $a$. A Frobenius element at $u$ is an element $F$ of $\pi_1(\mathbb A^2)$ which, for some point $w$ over $u$ of the pro-étale universal covering of $\mathbb A^2$, satisfies $w(F b) = w(b)^{q^r}$ for all functions $b$ on the covering; $F$ is an arithmetic Frobenius element, and changing $w$ conjugates $F$.
--
--   (This is Chebotarev's density theorem for the affine plane over a finite field, in its qualitative form: for $r$ large and divisible, the Frobenius elements at the $\mathbb F_{q^r}$-points of $\mathbb A^2$ fill the whole geometric monodromy group. The condition "divisible" is needed, because the degree of a Frobenius element fixes its class modulo the geometric monodromy group. The theorem is the arithmetic input of Katz's theorem on space-filling curves. The proof restricts $\rho$ to a line in $\mathbb A^2$ over a finite extension which has the same geometric monodromy group, and applies the Riemann hypothesis for curves over finite fields there, in the form of the point counts of Stepanov and Bombieri.)
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_SpFA_002`, whose import closure is a library on étale fundamental groups and étale sheaves built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). For a domain `A` with fraction field `K`, `maxUnram A K` is the maximal subextension of `AlgebraicClosure K` which is unramified over `A` (the compositum of the finite Galois subextensions unramified over `A`), and `Pi1 A K = maxUnram A K ≃ₐ[K] maxUnram A K` with the Krull topology; for `A` normal this is $\pi_1(\operatorname{Spec} A)$. `proChart A K A` is the integral closure of `A` in `maxUnram A K`, that is the coordinate ring of the pro-étale universal covering of $\operatorname{Spec} A$, with its action of `Pi1 A K`. `pi1geo A K p` is the subgroup of the `σ` with `σ x = x` for every constant `x`, that is for every `x : maxUnram A K` with `x ^ p ^ n = x` for some `n ≥ 1`; these are the elements algebraic over the prime field $\mathbb F_p$, so this is the geometric fundamental group.
--
--   The plane is written as `Fq[X][X]` with fraction field `FractionRing Fq[X][X]`: the inner variable `C X` is $x$ and the outer variable `X` is $y$. The conclusion gives for each `g` in the image of the geometric fundamental group a ring homomorphism `u : Fq[X][X] →+* Ω`, a ring homomorphism `w : proChart … →+* Ω` and an element `F` of `Pi1`, with four clauses: the values of `u` are fixed by the $q^r$-power map, so `u` is a point with coordinates in the field with $q^r$ elements inside `Ω`; `w` lies over `u`; `F` acts as the $q^r$-power map at `w`; and `ρ F = g` (an equality, not only conjugacy).
--
--   `G` is an arbitrary group without topology; `hρ` says that the kernel of `ρ` is open for the Krull topology, equivalently that `ρ` is continuous for the discrete topology on `G`; its image is then finite.
-- source:
--   N. M. Katz, Space filling curves over finite fields, Math. Res. Lett. 6 (1999), 613-624, and Corrections, Math. Res. Lett. 8 (2001), 689-691; J.-P. Serre, Zeta and L functions, in Arithmetical Algebraic Geometry (1965), 82-92; E. Bombieri, Counting points on curves over finite fields (d'après S. A. Stepanov), Séminaire Bourbaki 430 (1973)

import Mathlib
import Definitions.hex_8a.hex_09.Def_RPLib_FX_SpFA_002
set_option autoImplicit false

open Polynomial
open RamanujanPetersson RamanujanPetersson.CurveCoh RamanujanPetersson.FibBoundB RamanujanPetersson.SpaceFillA

theorem RamanujanPetersson.SpaceFillA.exists_frobenius_eq_of_mem_map_pi1geo
    (p : ℕ) [Fact p.Prime] (Fq : Type) [Field Fq] [Fintype Fq] [CharP Fq p]
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharP Ω p] (G : Type) [Group G]
    (ρ : Pi1 Fq[X][X] (FractionRing Fq[X][X]) →* G)
    (hρ : IsOpen (ρ.ker : Set (Pi1 Fq[X][X] (FractionRing Fq[X][X])))) :
    ∃ r₀ N : ℕ, 0 < N ∧ ∀ r : ℕ, r₀ ≤ r → N ∣ r →
      ∀ g ∈ (pi1geo Fq[X][X] (FractionRing Fq[X][X]) p).map ρ,
        ∃ (u : Fq[X][X] →+* Ω) (w : proChart Fq[X][X] (FractionRing Fq[X][X]) Fq[X][X] →+* Ω)
          (F : Pi1 Fq[X][X] (FractionRing Fq[X][X])),
          (∀ a : Fq[X][X], u a ^ (Fintype.card Fq ^ r) = u a) ∧
          (∀ a : Fq[X][X], w (algebraMap Fq[X][X] _ a) = u a) ∧
          (∀ b : proChart Fq[X][X] (FractionRing Fq[X][X]) Fq[X][X],
            w (F • b) = w b ^ (Fintype.card Fq ^ r)) ∧
          ρ F = g := by
  sorry
