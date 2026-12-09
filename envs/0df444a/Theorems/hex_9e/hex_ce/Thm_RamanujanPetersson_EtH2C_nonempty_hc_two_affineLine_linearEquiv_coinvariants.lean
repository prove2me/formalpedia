-- Prove2me | Theorems.hex_9e.hex_ce.Thm_RamanujanPetersson_EtH2C_nonempty_hc_two_affineLine_linearEquiv_coinvariants
-- name    : RamanujanPetersson.EtH2C.nonempty_hc_two_affineLine_linearEquiv_coinvariants
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:58:20.941321+00:00
-- url     : https://prove2.me/theorems/9ece8719-822e-57a3-8ac7-7d922dbbcf43
-- title:
--   $H^2_c(\mathbb{A}^1_k, G)$ is isomorphic to the $\pi_1$-coinvariants of the generic stalk of an arithmetic lisse étale sheaf $G$, $k$ an algebraic closure of a finite field
-- statement:
--   Let $\mathbb{F}$ be a finite field of characteristic $p$ and let $k$ be an algebraically closed field that is algebraic over $\mathbb{F}$ (so $k$ is an algebraic closure of $\mathbb{F}$); let $F_k$ be a field of fractions of $k[X]$. Let $\ell \neq p$ be a prime, let $m \ge 1$, and let $\Lambda$ be a finite commutative ring with $\ell^m \cdot \Lambda = 0$. Let $\mathbb{A}^1_k = \operatorname{Spec} k[X]$, with the open immersion $j\colon \mathbb{A}^1_k \to \mathbb{P}^1_k$, and let $G$ be a lisse sheaf of $\Lambda$-modules on the small étale site of $\mathbb{A}^1_k$: for every point $x$ of $\mathbb{A}^1_k$ there are an étale morphism $U \to \mathbb{A}^1_k$, a point $v \in U$ over $x$ and a finitely generated $\Lambda$-module $M$ such that $G|_U$ is isomorphic to the constant sheaf $M_U$.
--
--   For a Dedekind-type base ring $A$ with fraction field $K$ write $K_U(A) \subseteq \overline{K}$ for the maximal extension of $K$ unramified over $A$ (the compositum of the finite Galois extensions of $K$ in $\overline{K}$ that are unramified over $A$) and $\pi_1(A) = \operatorname{Gal}(K_U(A)/K)$ with its Krull topology. Let $\bar\eta$ be the geometric generic point of $\mathbb{A}^1_k$ (a separable closure of the residue field at the generic point), $G_{\bar\eta}$ the generic stalk, and $\rho_G\colon \pi_1(k[X]) \to \operatorname{End}_\Lambda(G_{\bar\eta})$ the fibre representation: the Galois action on $G_{\bar\eta}$, which factors through the restriction map to $\pi_1(k[X]) = \operatorname{Gal}(K_U(k[X])/F_k)$ because $G$ is lisse. Assume that $G$ is arithmetic, i.e. $\rho_G$ comes from the arithmetic fundamental group of $\mathbb{A}^1_{\mathbb{F}}$: there is a representation $\rho$ of $\pi_1(\mathbb{F}[T]) = \operatorname{Gal}(K_U(\mathbb{F}[T])/\mathbb{F}(T))$ on $G_{\bar\eta}$ with open kernel such that $\rho_G = \rho \circ \varphi$, where $\varphi\colon \pi_1(k[X]) \to \pi_1(\mathbb{F}[T])$ is the comparison map: conjugation by a field isomorphism $\iota\colon K_U(k[X]) \cong K_U(\mathbb{F}[T])$ identifies $\pi_1(k[X])$ with the geometric fundamental group $\pi_1^{\mathrm{geo}}(\mathbb{F}[T])$ (the automorphisms fixing every element algebraic over $\mathbb{F}$), followed by the inclusion. Then there is an isomorphism of $\Lambda$-modules
--
--   $$H^2_c(\mathbb{A}^1_k, G) \;\cong\; (G_{\bar\eta})_{\pi_1(k[X])} = G_{\bar\eta} \big/ \langle \rho_G(\sigma)v - v : \sigma \in \pi_1(k[X]),\ v \in G_{\bar\eta} \rangle,$$
--
--   where cohomology with compact supports is computed through the compactification $\mathbb{A}^1_k \subset \mathbb{P}^1_k \to \operatorname{Spec} k$: $H^n_c(\mathbb{A}^1_k, G) = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1_k}, j_! G)$, with $j_!$ the extension by zero.
--
--   (Classically $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}(-1)$ for every lisse $G$, by the trace map of SGA 4, Exposé XVIII; over the algebraically closed field $k$ the Tate twist $(-1)$ is trivial after a choice of roots of unity. For the constant sheaf $\Lambda$ the statement gives $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$.)
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_EtH2C_077`, whose import closure is a library of étale sheaf theory on schemes, curves and Galois groups built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects in the statement are: `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `A1 k` = `Spec (CommRingCat.of (Polynomial k))`; `IsLisse Λ G` = `∀ x, ∃ (U : X.Etale) (v : U.left), U.hom v = x ∧ ∃ M : ModuleCat Λ, Module.Finite Λ M ∧ Nonempty ((pull U.hom Λ).obj G ≅ constSh Λ U.left M)`, where `pull f Λ` is the sheaf pullback along the induced functor of small étale sites and `constSh` the constant sheaf; `A1.cpt k` = the compactification of `A1 k ⟶ Spec k` by the open chart `A1 k ⟶ P1 k` of the projective line (closed immersion the identity of `P1 k`, proper map `P1 k ⟶ Spec k`), and `(A1.cpt k).Hc Λ Set.univ G 2` is `Abelian.Ext` of degree $2$ from the constant sheaf $\Lambda_{\mathbb{P}^1_k}$ to $j_! G$ (`j_!` = the left adjoint of the restriction along the open immersion). `stalk Λ G (GenBr.genPt (Polynomial k))` is the stalk of `G` at the geometric point given by a separable closure of the residue field of the generic point `GenBr.genPt A = (⊥ : PrimeSpectrum A)`. `Pi1 A K` = `maxUnram A K ≃ₐ[K] maxUnram A K`, where `maxUnram A K : IntermediateField K (AlgebraicClosure K)` is the supremum of the finite Galois subextensions unramified over `A`; `Rfin Fq (RatFunc Fq)` = `FunctionField.ringOfIntegers Fq (RatFunc Fq)` (the integral closure of $\mathbb{F}[T]$ in $\mathbb{F}(T)$, i.e. $\mathbb{F}[T]$). `EssSurj.fibRep A K G hG : Representation Λ (Pi1 A K) (stalk Λ G (GenBr.genPt A))` is the Galois action `galRep` on the generic stalk factored through the (surjective) restriction map `genToPi1` from the absolute Galois group of the generic point to `Pi1 A K`. `phiG p Fq k FK` = `(pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)).subtype.comp cmpR`, where `pi1geo A K q` is the subgroup of automorphisms fixing every `x` with `x ^ (q ^ n) = x` for some `n ≥ 1` (the constants), and `cmpR` is `cmpA1 : Pi1 k[X] FK ≃ₜ* pi1geo Fq[X] (RatFunc Fq) q`, `cmpA1 g = iotaA1 ∘ g ∘ iotaA1⁻¹`, transported along the equality `maxUnram Fq[X] (RatFunc Fq) = maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)`; `iotaA1 : maxUnram k[X] FK ≃+* maxUnram Fq[X] (RatFunc Fq)` is the library's field identification (the same `iotaA1`/`cmpA1` as in the published theorem `Polynomial.exists_continuousMulEquiv_galois_maxUnramified_algClosed_geometric`). `Representation.Coinvariants` is Mathlib's module of coinvariants. The hypotheses `[CharP Fq p]`, `[Fact p.Prime]`, `[Finite Λ]`, `l.Prime`, `l ≠ p`, `0 < m` and `((l ^ m : ℕ) : Λ) = 0` encode $\Lambda$ finite and killed by $\ell^m$ with $\ell \ne p$; `[DecidableEq (RatFunc Fq)]` is a technical instance. The statement is not vacuous: for $k$ = `AlgebraicClosure (ZMod 2)`, $F_k$ = `RatFunc k`, $\ell = 3$, $m = 1$, $\Lambda = \mathbb{Z}/3$ and $G$ the constant sheaf $\Lambda$ (which is lisse, with trivial fibre representation, so $\rho$ = the trivial representation works) all hypotheses hold and the conclusion is $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$; for nonconstant arithmetic $G$ the coinvariants can be $0$, so the right side genuinely depends on $G$.
-- source:
--   SGA 4, Exposé XVIII (the trace map and H^2_c of curves); SGA 4 1/2, [Rapport] and Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2 (H^2_c of a lisse sheaf on a curve as Tate-twisted coinvariants); lemma H2C of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_cb.hex_30.Def_RPLib_FX_EtH2C_077
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits
open RamanujanPetersson RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPi1Geo
  RamanujanPetersson.Places CurveCoh RamanujanPetersson.EtH2C

theorem RamanujanPetersson.EtH2C.nonempty_hc_two_affineLine_linearEquiv_coinvariants
    (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
    [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra (Polynomial k) FK]
    [IsFractionRing (Polynomial k) FK] {Λ : Type} [CommRing Λ] [Finite Λ]
    (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    (ρ : Representation Λ (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (stalk Λ G (GenBr.genPt (Polynomial k))))
    (hρ : IsOpen (ρ.ker : Set (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq))))
    (hρG : EssSurj.fibRep (Polynomial k) FK G hG = ρ.comp (phiG p Fq k FK))
    (l m : ℕ) (hl : l.Prime) (hlp : l ≠ p) (hm : 0 < m) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    Nonempty ((A1.cpt k).Hc Λ Set.univ G 2 ≃ₗ[Λ]
      Representation.Coinvariants (EssSurj.fibRep (Polynomial k) FK G hG)) := by
  sorry
