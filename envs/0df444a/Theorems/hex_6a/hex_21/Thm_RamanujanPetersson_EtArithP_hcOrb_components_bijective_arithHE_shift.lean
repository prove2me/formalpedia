-- Prove2me | Theorems.hex_6a.hex_21.Thm_RamanujanPetersson_EtArithP_hcOrb_components_bijective_arithHE_shift
-- name    : RamanujanPetersson.EtArithP.hcOrb_components_bijective_arithHE_shift
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T08:10:37.31219+00:00
-- url     : https://prove2.me/theorems/6a21673b-4b2d-51a9-b0d0-259fb6598ff0
-- title:
--   Compactly supported $H^0$ of a Frobenius orbit of points: the stalk components are a bijection and the arithmetic Frobenius acts as the twisted shift
-- statement:
--   All sheaves are étale sheaves of $\Lambda$-modules, for a commutative ring $\Lambda$. A compactification $c$ of a morphism of schemes $f\colon X \to B$ is an open immersion $j\colon X \to Z$, a closed immersion $i\colon Z \to P$ and a proper morphism $\bar f\colon P \to B$ with $\bar f \circ i \circ j = f$; we assume $P$ locally Noetherian and quasi-compact. For a locally closed subset $S \subseteq X$ and a sheaf $F$ on $X$ let $F_S$ be $F$ restricted to $S$ and extended by zero, and let $H^0_c(S, F) = \operatorname{Ext}^0(\Lambda_P, i_* j_! F_S)$. Let $d$ be an automorphism of the compactification (automorphisms $\sigma = d_X$ of $X$, $d_B$ of $B$, $d_Z$ of $Z$, $d_P$ of $P$ compatible with $j$, $i$, $\bar f$), and let $(A, \varphi)$ be a Weil sheaf on $(X, \sigma)$: a sheaf $A$ with an isomorphism $\varphi\colon \sigma^* A \cong A$. For a finite set $S$ of points of $X$ with $\sigma^{-1}(S) = S$, the arithmetic Frobenius $\mathrm{Frob}\colon H^0_c(S, A) \to H^0_c(S, A)$ is pull-back along $d_P$ followed by $\varphi$.
--
--   Let $K$ be a separably closed field with a ring automorphism $\tau$, and $\sigma_K$ the induced automorphism of $\operatorname{Spec} K$. For a $K$-point $p\colon \operatorname{Spec} K \to X$ let $\bar p$ be the geometric point it defines, $A_{\bar p}$ the stalk, and $\operatorname{mv}(p) = \sigma^{-1} \circ p \circ \sigma_K$ (so $\sigma \circ \operatorname{mv}(p) = p \circ \sigma_K$). The stalk transport $T_p\colon A_{\bar p} \to A_{\overline{\operatorname{mv}(p)}}$ is the identification $A_{\bar p} \cong (\sigma^* A)_{\overline{\operatorname{mv}(p)}}$ given by this square, followed by $\varphi$. For a $K$-point $s$ let $s_0 = s$, $s_{i+1} = \operatorname{mv}(s_i)$ be its orbit, and for $\alpha \in H^0_c(S, A)$ and a $K$-point $p$ with image in $S$ let $\alpha_{\bar p} \in A_{\bar p}$ be the germ of $\alpha$ at $\bar p$ (the stalk of $i_* j_! A_S$ at $i j \bar p$, identified with $A_{\bar p}$).
--
--   Assume: every point of $S$ is closed in $P$; every closed point $y$ of $P$ has trivial absolute Galois group $\operatorname{Aut}(\kappa(y)^{\mathrm{sep}} / \kappa(y))$; all $s_i$ have image in $S$; $i \mapsto$ (image of $s_i$) is a bijection $\{0, \dots, n-1\} \to S$; and $K$ is separable over the residue field of the image of each $s_i$, $i < n$. (This is the situation of a closed point of degree $n$ of a variety over $\mathbb F_q$ seen over $\bar{\mathbb F}_q$, with $\sigma$ the Frobenius.) Then
--
--   1. the germ map $H^0_c(S, A) \to \prod_{i < n} A_{\bar s_i}$, $\alpha \mapsto (\alpha_{\bar s_i})_i$, is bijective, and
--   2. for every $i \ge 0$ and $\alpha$: $\mathrm{Frob}(\alpha)_{\bar s_{i+1}} = T_{s_i}(\alpha_{\bar s_i})$, i.e. under 1 the arithmetic Frobenius is the cyclic shift of the components twisted by the stalk transports.
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_EtArithP_014`, whose import closure is a library of étale sheaf theory on schemes built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects in the statement are: `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `Cpt f` = a compactification (`P`, `Z`, `j`, `i`, `fbar` with `IsOpenImmersion j`, `IsClosedImmersion i`, `IsProper fbar`, `j ≫ i ≫ fbar = f`); `c.Hc Λ S F 0` = `H Λ ((c.ext Λ).obj (cut Λ S F)) 0`, where `H Λ G n` is `Abelian.Ext` of degree `n` from the constant sheaf `Λ` to `G`, `c.ext` = `i_* ∘ j_!` and `cut Λ S F` = $F_S$; `CptIso c c` = the automorphism data `eX`, `eB`, `eZ`, `eP` with the three commuting squares, and $\sigma$ = `d.eX`; `WeilSh Λ d.eX` = a sheaf `G` with `φ : (pull d.eX.hom Λ).obj G ≅ G`; `arithHE d hσ A 0` = the arithmetic Frobenius on `c.Hc Λ S A.G 0` (transport along `d` of `i_* j_! (A_S)`, then `φ`); `Gal y` = `SeparableClosure κ(y) ≃ₐ[κ(y)] SeparableClosure κ(y)`; `ptCtr p` = the image point of `p` (`Scheme.SpecToEquivOfField`); `PtSep p` = `Algebra.IsSeparable κ(ptCtr p) K`; `orbK τ σ s i` = $s_i$ (with `movePt (sigK τ) σ p = (sigK τ).hom ≫ p ≫ σ.inv`, `sigK τ` = `Spec.map` of `τ`); `kPt p` = the geometric point `p` and `(kPt p).stalkF Λ` its stalk functor; `hcCmp c _ p _ F α` = $\alpha_{\bar p}$ (evaluation of `α` at the geometric point `p ≫ j ≫ i` of `P`, then the identifications $(i_* j_! F_S)_{\overline{ijp}} \cong (F_S)_{\bar p} \cong F_{\bar p}$); `stkT τ σ A p` = $T_p$ (stalk transport along the square `mv(p) ≫ σ = sigK τ ≫ p`, then `φ`); `isLocallyClosed_finset` is the proof that a finite set of points closed in `P` is locally closed in `X`. The statement is not vacuous: e.g. for $K$ algebraically closed, $X = B = Z = P = \operatorname{Spec} K$ with identity maps, $\sigma = \sigma_K$, $n = 1$ and $S = X$, all hypotheses hold, and part 1 says $H^0_c(S, A) \cong A_{\bar s}$.
-- source:
--   SGA 4 1/2, Rapport (Deligne), §1 (Frobenius on stalks at closed points and on cohomology with compact support); SGA 5, Exposé XV; lemma Pa6f (step VI) of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_c2.hex_fb.Def_RPLib_FX_EtArithP_014

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory Limits
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

theorem RamanujanPetersson.EtArithP.hcOrb_components_bijective_arithHE_shift
    {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [IsSepClosed K] {X B : Scheme.{u}} {f : X ⟶ B}
    (c : Cpt f) [IsLocallyNoetherian c.P] [CompactSpace c.P] (d : CptIso c c) (τ : K ≃+* K)
    (S : Finset X) (hS : ∀ x ∈ S, IsClosed ({c.i (c.j x)} : Set c.P))
    (hσ : d.eX.inv ⁻¹' (S : Set X) = S)
    (hG : ∀ y : c.P, IsClosed ({y} : Set c.P) → Subsingleton (Gal y))
    (A : WeilSh Λ d.eX) (s : Spec (CommRingCat.of K) ⟶ X) (n : ℕ)
    (hp : ∀ i : ℕ, ptCtr (orbK τ d.eX s i) ∈ (S : Set X))
    (he : Function.Bijective (fun i : Fin n => (⟨ptCtr (orbK τ d.eX s i), Finset.mem_coe.1 (hp i)⟩ : S)))
    (hs : ∀ i : Fin n, PtSep ((orbK τ d.eX s i ≫ c.j) ≫ c.i)) :
    Function.Bijective (fun (α : c.Hc Λ (S : Set X) A.G 0) (i : Fin n) =>
        hcCmp c (isLocallyClosed_finset c S hS) (orbK τ d.eX s i) (hp i) A.G α) ∧
      ∀ (i : ℕ) (α : c.Hc Λ (S : Set X) A.G 0),
        hcCmp c (isLocallyClosed_finset c S hS) (orbK τ d.eX s (i + 1)) (hp (i + 1)) A.G
            (arithHE d hσ A 0 α) =
          (stkT τ d.eX A (orbK τ d.eX s i)).hom
            (hcCmp c (isLocallyClosed_finset c S hS) (orbK τ d.eX s i) (hp i) A.G α) := by
  sorry
