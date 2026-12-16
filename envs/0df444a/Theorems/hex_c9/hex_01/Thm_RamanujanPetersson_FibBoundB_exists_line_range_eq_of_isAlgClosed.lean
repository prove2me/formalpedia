-- Prove2me | Theorems.hex_c9.hex_01.Thm_RamanujanPetersson_FibBoundB_exists_line_range_eq_of_isAlgClosed
-- name    : RamanujanPetersson.FibBoundB.exists_line_range_eq_of_isAlgClosed
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-16T17:50:39.496378+00:00
-- url     : https://prove2.me/theorems/c9014a9e-a0ee-5283-813a-ecb84bd688f8
-- title:
--   A Bertini theorem for the fundamental group of the affine plane over an algebraically closed field: some line through the origin has the same image in any finite quotient
-- statement:
--   Let $K$ be an algebraically closed field of any characteristic, $\mathbb A^2_K = \operatorname{Spec} K[x_0, x_1]$ and $\mathbb A^1_K = \operatorname{Spec} K[t]$, and let $\pi_1$ denote the étale fundamental group (with base point the geometric generic point). Let $G$ be a group and
--   $$\rho : \pi_1(\mathbb A^2_K) \to G$$
--   a homomorphism with open kernel. **Then** there is an element $s \in K$ such that the line through the origin
--   $$i : \mathbb A^1_K \to \mathbb A^2_K, \qquad t \mapsto (s t, t)$$
--   satisfies
--   $$\rho\big(i_*\, \pi_1(\mathbb A^1_K)\big) = \rho\big(\pi_1(\mathbb A^2_K)\big).$$
--   Equivalently: for every connected finite Galois étale covering $Y \to \mathbb A^2_K$ there is a line through the origin over which $Y$ stays connected.
--
--   Here $i_* : \pi_1(\mathbb A^1_K) \to \pi_1(\mathbb A^2_K)$ is the homomorphism induced by $i$. It is well defined up to conjugation; the choice is fixed by a path $w$ between the base points, that is, by an extension of the ring homomorphism $i^* : K[x_0, x_1] \to K[t]$, $x_0 \mapsto s t$, $x_1 \mapsto t$, to the pro-étale universal coverings.
--
--   (This is a Bertini theorem for the fundamental group of the affine plane. The usual form is for a general line in the family of all lines. Here the lines all pass through a given point, the origin. In characteristic $0$ the group $\pi_1(\mathbb A^2_K)$ is trivial; in characteristic $p$ it is very large, and the line depends on $\rho$.)
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_FibB_007`, whose import closure is a library on étale fundamental groups and étale sheaves built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). For a domain `A` with fraction field `F`, `maxUnram A F` is the maximal subextension of `AlgebraicClosure F` which is unramified over `A` (the compositum of the finite Galois subextensions unramified over `A`), and `Pi1 A F = maxUnram A F ≃ₐ[F] maxUnram A F` with the Krull topology; for `A` normal this is $\pi_1(\operatorname{Spec} A)$. `proChart A F A` is the integral closure of `A` in `maxUnram A F`, that is the coordinate ring of the pro-étale universal covering of $\operatorname{Spec} A$, with its action of `Pi1 A F`.
--
--   The plane is `MvPolynomial (Fin 2) K`, and the line is the ring homomorphism `MvPolynomial.aeval ![C s * X, X]` to `K[X]`, which sends $x_0$ to $s t$ and $x_1$ to $t$. The map $i_*$ is not taken from a definition of the library but described by its properties. The conclusion gives a ring homomorphism `w` from `proChart` of the plane to `proChart` of the line which extends the ring homomorphism of the line (first clause), and a group homomorphism `i` from `Pi1` of the line to `Pi1` of the plane with `w (i σ • b) = σ • w b` (second clause). Since the covering is étale along the line, `i` is uniquely determined by `w`: it is $i_*$ for the path given by `w`. The third clause is the equality of the images `(ρ.comp i).range` and `ρ.range` in `G`.
--
--   `G` is an arbitrary group without topology; `hρ` says that the kernel of `ρ` is open for the Krull topology, equivalently that `ρ` is continuous for the discrete topology on `G`; its image is then finite.
-- source:
--   A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1; J.-P. Jouanolou, Théorèmes de Bertini et applications, Progress in Math. 42 (1983); N. M. Katz, Affine cohomological transforms, perversity, and monodromy, J. Amer. Math. Soc. 6 (1993), 149-222; N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132

import Mathlib
import Definitions.hex_ff.hex_37.Def_RPLib_FX_FibB_007
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

open Polynomial
open RamanujanPetersson RamanujanPetersson.CurveCoh RamanujanPetersson.FibBoundB

theorem RamanujanPetersson.FibBoundB.exists_line_range_eq_of_isAlgClosed
    (K : Type) [Field K] [IsAlgClosed K] (G : Type) [Group G]
    (ρ : Pi1 (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) →* G)
    (hρ : IsOpen (ρ.ker : Set (Pi1 (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))))) :
    ∃ (s : K)
      (w : proChart (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial (Fin 2) K) →+*
        proChart K[X] (RatFunc K) K[X])
      (i : Pi1 K[X] (RatFunc K) →* Pi1 (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))),
      (∀ a : MvPolynomial (Fin 2) K, w (algebraMap (MvPolynomial (Fin 2) K) _ a) =
        algebraMap K[X] _ (MvPolynomial.aeval ![C s * X, X] a)) ∧
      (∀ (σ : Pi1 K[X] (RatFunc K))
        (b : proChart (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial (Fin 2) K)),
        w (i σ • b) = σ • w b) ∧
      (ρ.comp i).range = ρ.range := by
  sorry
