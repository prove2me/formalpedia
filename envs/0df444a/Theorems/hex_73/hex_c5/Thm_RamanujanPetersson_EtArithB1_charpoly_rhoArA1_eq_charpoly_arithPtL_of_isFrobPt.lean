-- Prove2me | Theorems.hex_73.hex_c5.Thm_RamanujanPetersson_EtArithB1_charpoly_rhoArA1_eq_charpoly_arithPtL_of_isFrobPt
-- name    : RamanujanPetersson.EtArithB1.charpoly_rhoArA1_eq_charpoly_arithPtL_of_isFrobPt
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:55:05.789574+00:00
-- url     : https://prove2.me/theorems/73c524e3-4f4d-5ff0-9d4a-1a493f56d70b
-- title:
--   Arithmetic monodromy of a lisse Weil sheaf on the affine line: Frobenius elements at a point act with the characteristic polynomial of the stalk Frobenius
-- statement:
--   Let $\mathbb F_q$ be a finite field of characteristic $p$, $k$ an algebraically closed field algebraic over $\mathbb F_q$, $F$ a fraction field of $k[X]$, and $\Lambda$ a finite commutative ring. For a Noetherian integrally closed domain $A$ with fraction field $K$ let $K_U \subseteq \bar K$ be the compositum of the finite Galois extensions $L/K$ in which every prime of the integral closure of $A$ has trivial inertia, and $\pi_1(A) = \operatorname{Gal}(K_U/K)$ (Krull topology), acting on the integral closure $\tilde A$ of $A$ in $K_U$. Let $\varphi \in \pi_1(\mathbb F_q[X])$ be a Frobenius lift: $\varphi(c) = c^q$ for every $c \in K_U$ with $c^{q^n} = c$ for some $n > 0$. Through the library's field identification $\iota\colon K_U(k[X], F) \cong K_U(\mathbb F_q[X], \mathbb F_q(X))$ (which matches $\pi_1(k[X])$ with the geometric fundamental group of $\mathbb A^1_{\mathbb F_q}$), put $\tilde\sigma = \iota^{-1} \varphi \iota$, an automorphism of $K_U(k[X], F)$.
--
--   Let $\tau_A$ be a ring automorphism of $k[X]$ and $\tau_F$ one of $F$ with $\tau_F|_{k[X]} = \tau_A$ and $\tilde\sigma|_F = \tau_F$, and let $\sigma = \operatorname{Spec}(\tau_A)$ be the induced automorphism of $\mathbb A^1_k = \operatorname{Spec} k[X]$. Let $G$ be a lisse étale sheaf of $\Lambda$-modules on $\mathbb A^1_k$ (étale locally constant with finitely generated values) with a Weil structure $\varphi_G\colon \sigma^* G \cong G$. Its arithmetic monodromy representation $\rho\colon \pi_1(\mathbb F_q[X]) \to \operatorname{GL}(G_{\bar\eta})$ on the generic stalk is the unique homomorphism with open kernel that restricts, along $\pi_1(k[X]) \cong \pi_1^{\mathrm{geo}}$, to the geometric monodromy of $G$ and sends $\varphi$ to the Frobenius $\Phi_\eta$ of $G_{\bar\eta}$ induced by $\varphi_G$ and $\tilde\sigma$.
--
--   Let $\tau_k$ be a ring automorphism of $k$ with $\operatorname{Spec}(\tau_k) = \sigma_k$, and for a $k$-point $s\colon \operatorname{Spec} k \to \mathbb A^1_k$ let $\operatorname{mv}(s) = \sigma^{-1} \circ s \circ \sigma_k$ and $s_j = \operatorname{mv}^j(s)$. Let $x$ be a $k$-point with $x_r = x$ for some $r \ge 0$, such that each $s = x_j$ has closed image point and $k$ is separable over its residue field. The stalk Frobenius $\operatorname{Frob}_x\colon G_{\bar x} \to G_{\bar x}$ is the composite of the $r$ stalk transports $G_{\bar x_j} \to (\sigma^* G)_{\bar x_{j+1}} \xrightarrow{\varphi_G} G_{\bar x_{j+1}}$. Let $u\colon \mathbb F_q[X] \to k[X] \xrightarrow{x^\#} k$ be the place of $x$, assume its image is finite, and let $F \in \pi_1(\mathbb F_q[X])$ be a Frobenius element at $u$ for $\tau_k^r$: some ring map $w\colon \tilde A \to k$ ($A = \mathbb F_q[X]$) extending $u$ satisfies $w(F b) = \tau_k^r(w(b))$ for all $b$. If $G_{\bar\eta}$ and $G_{\bar x}$ are free of finite rank over $\Lambda$, then
--
--   $$\operatorname{charpoly}(\rho(F)) = \operatorname{charpoly}(\operatorname{Frob}_x).$$
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_EtArithB1_017`, whose import closure is a library of étale sheaf theory and Galois theory of function fields built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects in the statement are: `maxUnram A K` = $K_U$ (supremum of the finite Galois, unramified-over-`A` intermediate fields of `AlgebraicClosure K`) and `Pi1 A K` = `maxUnram A K ≃ₐ[K] maxUnram A K`; `CurveCoh.IsFrobLift A K q φ` = `∀ x, IsConst q x → φ x = x ^ q` (`IsConst q x` = `∃ n > 0, x ^ q ^ n = x`); `sigTA1 p Fq k FK φ` = $\tilde\sigma$; `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `pull f Λ` = pull-back of étale sheaves; `EtArithA.specAut τ` = `Spec.map τ` as an isomorphism and `EtArithA.sigK τk` = `specAut τk`; `IsLisse Λ G` = every point has an étale neighbourhood on which `G` is constant with a finitely generated value; `stalk Λ G (genPt k[X])` = the stalk at the generic point $\eta$ (geometric point over its residue field's separable closure); `rhoArA1 … G φG hG` = $\rho$; `IsPtOver e σ r x` = `Function.IsPeriodicPt (movePt e σ) r x` with `movePt e σ s = e.hom ≫ s ≫ σ.inv`; `orbitPt e σ x j` = $x_j$; `ptCtr s` = the image point of `s` (`Scheme.SpecToEquivOfField`) and `PtSep s` = `Algebra.IsSeparable κ(ptCtr s) k`; `(EtArithA.kPt x).stalkF Λ` = the stalk functor at the geometric point `x`; `arithPtL τk σ ⟨G, φG⟩ r x hP` = $\operatorname{Frob}_x$ (`r`-fold composite of the Weil stalk transports `stkT`); `(Spec.preimage x).hom.comp (mapRingHom (algebraMap Fq k))` = $u$; and `IsFrobPt A K Fr u F` = `∃ w : proChart A K A →+* k, w.comp (algebraMap A _) = u ∧ ∀ b, w (F • b) = Fr (w b)` with `proChart A K A` = `integralClosure A (maxUnram A K)`; `rhoArA1` is characterised by the library lemmas `rhoArA1_cmp`, `rhoArA1_phi`, `isOpen_ker_rhoArA1` and `rhoArA1_unique`. The hypotheses are satisfiable: with $q = p^e$, $\tau_k(z) = z^q$ and $\tau_A$ the coefficientwise $\tau_k$, the source library constructs $\tau_F$ satisfying both compatibilities for every Frobenius lift $\varphi$ (`sigTA1_hs`), a $k$-point whose coordinate $x^\#(X)$ and constants are fixed by $z \mapsto z^{q^r}$ satisfies $x_r = x$, and Frobenius elements at every place exist (`Lefschetz.exists_isFrobPt`).
-- source:
--   SGA 4 1/2, Rapport (Deligne), §1-2 (Weil sheaves, arithmetic monodromy and Frobenius at closed points); SGA 1, Exposé V; step C5 of the Ramanujan-Petersson formalization (S4-EtArith-B1)

import Mathlib
import Definitions.hex_64.hex_f6.Def_RPLib_FX_EtArithB1_017

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.GalCover
  RamanujanPetersson.Lefschetz RamanujanPetersson.EtArithP RamanujanPetersson.EtArithB1

theorem RamanujanPetersson.EtArithB1.charpoly_rhoArA1_eq_charpoly_arithPtL_of_isFrobPt
    (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k]
    [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]
    (φ : RamanujanPetersson.Pi1 Fq[X] (RatFunc Fq)) (hφ : RamanujanPetersson.CurveCoh.IsFrobLift Fq[X] (RatFunc Fq) (Fintype.card Fq) φ)
    (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
    (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (RamanujanPetersson.maxUnram k[X] FK) c) =
      algebraMap FK (RamanujanPetersson.maxUnram k[X] FK) (τK c))
    (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
    (τk : k ≃+* k) (Λ : Type) [CommRing Λ] [Finite Λ] (G : EtSh Λ (Spec (CommRingCat.of k[X])))
    (φG : (pull (RamanujanPetersson.EtArithA.specAut τA).hom Λ).obj G ≅ G) (hG : IsLisse Λ G)
    [Module.Free Λ (stalk Λ G (genPt k[X]))] [Module.Finite Λ (stalk Λ G (genPt k[X]))]
    (r : ℕ) (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k[X]))
    [Module.Free Λ (((RamanujanPetersson.EtArithA.kPt x).stalkF Λ).obj G)] [Module.Finite Λ (((RamanujanPetersson.EtArithA.kPt x).stalkF Λ).obj G)]
    (hP : IsPtOver (RamanujanPetersson.EtArithA.sigK τk) (RamanujanPetersson.EtArithA.specAut τA) r x)
    (hS : ∀ j, PtSep (orbitPt (RamanujanPetersson.EtArithA.sigK τk) (RamanujanPetersson.EtArithA.specAut τA) x j))
    (hC : ∀ j, IsClosed ({ptCtr (orbitPt (RamanujanPetersson.EtArithA.sigK τk) (RamanujanPetersson.EtArithA.specAut τA) x j)} :
      Set (Spec (CommRingCat.of k[X]))))
    (hfin : (Set.range ((Spec.preimage x).hom.comp (mapRingHom (algebraMap Fq k)))).Finite)
    (F : RamanujanPetersson.Pi1 Fq[X] (RatFunc Fq))
    (hF : IsFrobPt Fq[X] (RatFunc Fq) ((τk : k →+* k) ^ r) ((Spec.preimage x).hom.comp (mapRingHom (algebraMap Fq k))) F) :
    LinearMap.charpoly ((rhoArA1 p Fq k FK φ hφ τA τK hs hτ Λ G φG hG F : (Module.End Λ (stalk Λ G (genPt k[X])))ˣ) :
      Module.End Λ (stalk Λ G (genPt k[X]))) =
      LinearMap.charpoly ((arithPtL τk (RamanujanPetersson.EtArithA.specAut τA) ⟨G, φG⟩ r x hP).toLinearMap :
        Module.End Λ (((RamanujanPetersson.EtArithA.kPt x).stalkF Λ).obj G)) := by
  sorry
