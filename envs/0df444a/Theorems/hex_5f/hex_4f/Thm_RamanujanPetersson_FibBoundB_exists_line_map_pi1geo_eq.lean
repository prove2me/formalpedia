-- Prove2me | Theorems.hex_5f.hex_4f.Thm_RamanujanPetersson_FibBoundB_exists_line_map_pi1geo_eq
-- name    : RamanujanPetersson.FibBoundB.exists_line_map_pi1geo_eq
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-16T17:54:06.503486+00:00
-- url     : https://prove2.me/theorems/5f4f5c07-d02d-5fdb-add4-2daa962ef4c8
-- title:
--   A Bertini theorem for the geometric monodromy on the affine plane over a finite field: some line through the origin, defined over a finite extension, has the same geometric monodromy group
-- statement:
--   Let $p$ be a prime and $\mathbb F_q$ a finite field of characteristic $p$. For a finite extension $k$ of $\mathbb F_q$ write $\mathbb A^1_k = \operatorname{Spec} k[t]$ and $\mathbb A^2_{k} = \operatorname{Spec} k[x, y]$, let $\pi_1$ denote the étale fundamental group (with base point the geometric generic point), and let $\pi_1^{\mathrm{geo}}(\mathbb A^n_k) \subseteq \pi_1(\mathbb A^n_k)$ be the geometric fundamental group, that is the kernel of $\pi_1(\mathbb A^n_k) \to \operatorname{Gal}(\bar k/k)$. Let $G$ be a group and
--   $$\rho : \pi_1(\mathbb A^2_{\mathbb F_q}) \to G$$
--   a homomorphism with open kernel. **Then** there are a finite extension $k'$ of $\mathbb F_q$ and an element $s \in k'$ such that the line through the origin
--   $$i : \mathbb A^1_{k'} \to \mathbb A^2_{\mathbb F_q}, \qquad t \mapsto (s t, t)$$
--   has the same geometric monodromy as the whole plane:
--   $$\rho\big(i_*\, \pi_1^{\mathrm{geo}}(\mathbb A^1_{k'})\big) = \rho\big(\pi_1^{\mathrm{geo}}(\mathbb A^2_{\mathbb F_q})\big).$$
--
--   Here $i_* : \pi_1(\mathbb A^1_{k'}) \to \pi_1(\mathbb A^2_{\mathbb F_q})$ is the homomorphism induced by $i$. It is well defined up to conjugation; the choice is fixed by a path $w$ between the base points, that is, by an extension of the ring homomorphism $i^* : \mathbb F_q[x, y] \to k'[t]$, $x \mapsto s t$, $y \mapsto t$, to the pro-étale universal coverings.
--
--   (This is the Bertini-type theorem which reduces statements on the geometric monodromy group of a lisse sheaf on a surface to a curve: a sheaf on $\mathbb A^2$ with finite monodromy keeps its geometric monodromy group after restriction to a suitable line, and this line is defined over a finite field. It is used in the proofs of equidistribution and of purity theorems, to choose a good curve for which Chebotarev's density theorem can be applied. The restriction to lines through a fixed point is part of the statement.)
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_FibB_007`, whose import closure is a library on étale fundamental groups and étale sheaves built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). For a domain `A` with fraction field `K`, `maxUnram A K` is the maximal subextension of `AlgebraicClosure K` which is unramified over `A` (the compositum of the finite Galois subextensions unramified over `A`), and `Pi1 A K = maxUnram A K ≃ₐ[K] maxUnram A K` with the Krull topology; for `A` normal this is $\pi_1(\operatorname{Spec} A)$. `proChart A K A` is the integral closure of `A` in `maxUnram A K`, that is the coordinate ring of the pro-étale universal covering of $\operatorname{Spec} A$, with its action of `Pi1 A K`. `pi1geo A K p` is the subgroup of the `σ` with `σ x = x` for every constant `x`, that is for every `x : maxUnram A K` with `x ^ p ^ n = x` for some `n ≥ 1`; these are the elements algebraic over the prime field $\mathbb F_p$, so this is the geometric fundamental group.
--
--   The plane is written as `Fq[X][X]` with fraction field `FractionRing Fq[X][X]`: the inner variable `C X` is $x$ and the outer variable `X` is $y$. The line is the ring homomorphism `eval₂ (eval₂RingHom (C.comp (algebraMap Fq k')) (C s * X)) X : Fq[X][X] → k'[X]`, which sends $c \in \mathbb F_q$ to $c$, $x$ to $s t$ and $y$ to $t$.
--
--   The map $i_*$ is not taken from a definition of the library but described by its properties. The conclusion gives a ring homomorphism `w` from `proChart` of the plane to `proChart` of the line which extends the ring homomorphism of the line (first clause), and a group homomorphism `i` from `Pi1` of the line to `Pi1` of the plane with `w (i σ • b) = σ • w b` (second clause). Since $\mathbb A^2$ is connected and the covering is étale along the line, `i` is uniquely determined by `w`: it is $i_*$ for the path given by `w`. The third clause is the equality of the two subgroups `(pi1geo …).map (ρ.comp i)` and `(pi1geo …).map ρ` of `G`.
--
--   `G` is an arbitrary group without topology; `hρ` says that the kernel of `ρ` is open for the Krull topology, equivalently that `ρ` is continuous for the discrete topology on `G`; its image is then finite.
-- source:
--   A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1; J.-P. Jouanolou, Théorèmes de Bertini et applications, Progress in Math. 42 (1983); N. M. Katz, Affine cohomological transforms, perversity, and monodromy, J. Amer. Math. Soc. 6 (1993), 149-222; N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132

import Mathlib
import Definitions.hex_ff.hex_37.Def_RPLib_FX_FibB_007
set_option autoImplicit false

open Polynomial
open RamanujanPetersson RamanujanPetersson.CurveCoh RamanujanPetersson.FibBoundB

theorem RamanujanPetersson.FibBoundB.exists_line_map_pi1geo_eq
    (p : ℕ) [Fact p.Prime] (Fq : Type) [Field Fq] [Fintype Fq] [CharP Fq p] (G : Type) [Group G]
    (ρ : Pi1 Fq[X][X] (FractionRing Fq[X][X]) →* G)
    (hρ : IsOpen (ρ.ker : Set (Pi1 Fq[X][X] (FractionRing Fq[X][X])))) :
    ∃ (k' : Type) (_ : Field k') (_ : Fintype k') (_ : Algebra Fq k') (s : k')
      (w : proChart Fq[X][X] (FractionRing Fq[X][X]) Fq[X][X] →+* proChart k'[X] (RatFunc k') k'[X])
      (i : Pi1 k'[X] (RatFunc k') →* Pi1 Fq[X][X] (FractionRing Fq[X][X])),
      (∀ a : Fq[X][X], w (algebraMap Fq[X][X] _ a) =
        algebraMap k'[X] _ (eval₂ (eval₂RingHom (C.comp (algebraMap Fq k')) (C s * X)) X a)) ∧
      (∀ (σ : Pi1 k'[X] (RatFunc k')) (b : proChart Fq[X][X] (FractionRing Fq[X][X]) Fq[X][X]),
        w (i σ • b) = σ • w b) ∧
      (pi1geo k'[X] (RatFunc k') p).map (ρ.comp i) =
        (pi1geo Fq[X][X] (FractionRing Fq[X][X]) p).map ρ := by
  sorry
