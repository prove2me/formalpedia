-- Prove2me | Theorems.hex_b0.hex_10.Thm_RamanujanPetersson_EtArithB2_lvl_tens_bijective_and_lvl_comm_arithPt
-- name    : RamanujanPetersson.EtArithB2.lvl_tens_bijective_and_lvl_comm_arithPt
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:13:18.592879+00:00
-- url     : https://prove2.me/theorems/b010a6fa-6424-5f85-a620-6c6d46fc95e4
-- title:
--   Change of coefficients for $R^q f_!$ at a closed stalk: the level map becomes bijective after $\Lambda \otimes_{\Lambda'}$ and commutes with Frobenius
-- statement:
--   All sheaves are étale sheaves of modules over a commutative ring. A compactification $c$ of a morphism of schemes $f\colon X \to B$ is an open immersion $j\colon X \to Z$, a closed immersion $i\colon Z \to P$ and a proper morphism $\bar f\colon P \to B$ with $\bar f \circ i \circ j = f$; for a sheaf $F$ of $\Lambda$-modules on $X$, $R^q f_! F = R^q \bar f_* (i_* j_! F)$. For a geometric point $\bar s$ of $B$ let $P_{\bar s}$, $X_{\bar s}$ be the fibres, $F|_{X_{\bar s}}$ the pull-back, and $H^q(P_{\bar s}, F) = \operatorname{Ext}^q(\Lambda, i_{\bar s *} j_{\bar s !} F|_{X_{\bar s}})$ (the same construction for the base-changed compactification). We say that $\bar f$ satisfies proper base change at $\bar s$ over $\Lambda$ if the base change map $\varinjlim_V H^0(P \times_B V, G) \to H^0(P_{\bar s}, G|_{P_{\bar s}})$ (colimit over the étale neighbourhoods $V$ of $\bar s$) is surjective for every sheaf $G$ of $\Lambda$-modules on $P$, and $H^{m+1}(P_{\bar s}, I|_{P_{\bar s}}) = 0$ for every injective sheaf $I$ on $P$ and every $m \ge 0$; then the proper base change isomorphism $(R^q f_! F)_{\bar s} \cong H^q(P_{\bar s}, F)$ holds in all degrees.
--
--   Let $\varphi\colon \Lambda' \to \Lambda$ be a ring homomorphism of commutative rings with $\Lambda$ finite. For a sheaf $F$ of $\Lambda$-modules, $\operatorname{res}_\varphi F$ is $F$ viewed as a sheaf of $\Lambda'$-modules, and $\rho\colon H^q(P_{\bar s}, F) \to H^q(P_{\bar s}, \operatorname{res}_\varphi F)$ is the map induced by restriction of scalars on Ext (over $\Lambda$, resp. $\Lambda'$). For a sheaf $F'$ of $\Lambda'$-modules and a map $u\colon F' \to \operatorname{res}_\varphi F$, if $\rho$ is bijective in degree $q$, the level map $\ell\colon (R^q f_! F')_{\bar s} \to (R^q f_! F)_{\bar s}$ is the composite $(R^q f_! F')_{\bar s} \cong H^q(P_{\bar s}, F') \xrightarrow{u} H^q(P_{\bar s}, \operatorname{res}_\varphi F) \xrightarrow{\rho^{-1}} H^q(P_{\bar s}, F) \cong (R^q f_! F)_{\bar s}$ (proper base change at both ends). It is $\varphi$-semilinear, so $a \otimes y \mapsto a\, \ell(y)$ defines a $\Lambda$-linear map $\ell_\Lambda\colon \Lambda \otimes_{\Lambda'} (R^q f_! F')_{\bar s} \to (R^q f_! F)_{\bar s}$.
--
--   Now let $K$ be a separably closed field with a ring automorphism $\tau$ and $\sigma_K$ the induced automorphism of $\operatorname{Spec} K$, and let $d$ be an automorphism of the compactification (automorphisms $\sigma_X$, $\sigma_B$, $\sigma_Z$, $\sigma_P$ compatible with $j$, $i$, $\bar f$). A Weil sheaf on $(X, \sigma_X)$ is a sheaf $G$ with an isomorphism $\sigma_X^* G \cong G$; then $R^q f_! G$ is a Weil sheaf on $(B, \sigma_B)$. Let $s\colon \operatorname{Spec} K \to B$ be a $K$-point with $\sigma_B^r \circ s = s \circ \sigma_K^r$ for some $r$ (a point defined over $\mathbb F_{q^r}$ when $\sigma_B$ is the $q$-Frobenius), $\bar s$ its geometric point, and $\operatorname{Frob}_s$ the arithmetic Frobenius on the stalk at $\bar s$ of a Weil sheaf on $(B, \sigma_B)$ (the $r$-fold composite of the stalk transports along $s \mapsto \sigma_B^{-1} \circ s \circ \sigma_K$ given by the Weil structure).
--
--   Assume that $\bar f$ satisfies proper base change over $\Lambda'$ and over $\Lambda$ at the geometric point of every $K$-point of $B$. Let $W'$ be a Weil sheaf of $\Lambda'$-modules and $W$ a Weil sheaf of $\Lambda$-modules on $(X, \sigma_X)$, and $u\colon W' \to \operatorname{res}_\varphi W$ an epimorphism of sheaves compatible with the Weil structures. Fix $q \ge 0$ with $\rho$ bijective in degree $q$ for $F = W$ at $\bar s$, assume $(R^{q+1} f_! \ker u)_{\bar s} = 0$, and that $(R^q f_! W')_{\bar s} \cong \Lambda'^n$ and $(R^q f_! W)_{\bar s} \cong \Lambda^n$ are free of the same rank $n$. Then
--
--   1. $\ell_\Lambda\colon \Lambda \otimes_{\Lambda'} (R^q f_! W')_{\bar s} \to (R^q f_! W)_{\bar s}$ is bijective, and
--   2. $\ell \circ \operatorname{Frob}_s = \operatorname{Frob}_s \circ \ell$ on $(R^q f_! W')_{\bar s}$.
--
--   (Typical use: $\Lambda' = \mathbb Z/\ell^{m+1}$, $\Lambda = \mathbb Z/\ell^m$ and $u$ the reduction of a flat $\mathbb Z/\ell^{m+1}$-sheaf modulo $\ell^m$; then the characteristic polynomials of Frobenius on the stalks at the two levels are compatible.)
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_EtArithB2_035`, whose import closure is a library of étale sheaf theory on schemes built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects in the statement are: `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `Cpt f` = a compactification (`P`, `Z`, `j`, `i`, `fbar` with `IsOpenImmersion j`, `IsClosedImmersion i`, `IsProper fbar`, `j ≫ i ≫ fbar = f`); `c.Rshriek Λ q = c.ext Λ ⋙ (push c.fbar Λ).rightDerived q` with `c.ext Λ` = $i_* j_!$; `GeomPt B` = geometric points, `s.stalkF Λ` = the stalk functor; `PBCGood Λ c.fbar s` = the proper base change hypothesis above (degree-0 surjectivity `BCSurj` and fibre vanishing `FibVan`); `fibCpt c s` = the base change of `c` to `s` (with `cptιX c s` the inclusion of the fibre of `X`) and `fibSh c s Λ F` = `(fibCpt c s).ext Λ` of the pull-back of `F` to the fibre; `H Λ G q` = `Abelian.Ext` of degree `q` from the constant sheaf `Λ` to `G`; `resSc φ X` = restriction of scalars (`sheafCompose` of `ModuleCat.restrictScalars φ`) and `resH φ _ G q : H Λ G q →+ H Λ' ((resSc φ _).obj G) q` = $\rho$; `lvl c s φ hg' hg u q hb` = $\ell$ (built from `pbcEquivC`, the proper base change isomorphism) and `lvl_smul` its semilinearity; `tensLvl φ g hg : Λ ⊗[Λ'] M' →ₗ[Λ] M` = $a \otimes y \mapsto a \cdot g(y)$ (for `φ.toAlgebra`); `CptIso c c` = an automorphism of the compactification (fields `eX`, `eB`, `eZ`, `eP` with commutation equations); `WeilSh Λ σ` = Weil sheaves (fields `G`, `φ : (pull σ.hom Λ).obj G ≅ G`) and `WeilHom Λ' W' W''` = maps of Weil sheaves (field `a`, the sheaf map); `resW φ W` = $\operatorname{res}_\varphi W$ with its induced Weil structure; `rshriekW d q W` = $R^q f_! W.G$ with its Weil structure on `(B, d.eB)`; `kPt s` = the geometric point given by `s : Spec K ⟶ B`; `sigK τ` = `Spec.map τ` as an isomorphism; `IsPtOver (sigK τ) d.eB r s` = `Function.IsPeriodicPt (movePt (sigK τ) d.eB) r s` with `movePt e σ s = e.hom ≫ s ≫ σ.inv`; and `arithPt τ d.eB W r s h` = $\operatorname{Frob}_s$ (the $r$-fold composite of the Weil stalk transports). The statement is not vacuous: e.g. for $X = Z = P = B = \operatorname{Spec} K$ with identity maps and all automorphisms equal to $\sigma_K$, $\Lambda' = \Lambda$, $\varphi = \mathrm{id}$, $q = 0$, $r = 1$, $s = \mathrm{id}$, $W$ the constant sheaf $\Lambda^n$ with its canonical Weil structure, $W' = \operatorname{res}_{\mathrm{id}} W$ and $u$ the identity, all hypotheses hold.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, 1977); SGA 5, Exposé VI; lemma B2 (level compatibility) of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_20.hex_97.Def_RPLib_FX_EtArithB2_035
set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory Limits
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP RamanujanPetersson.EtArithB2

theorem RamanujanPetersson.EtArithB2.lvl_tens_bijective_and_lvl_comm_arithPt
    {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] [Finite Λ] (φ : Λ' →+* Λ)
    {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K) {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f}
    (d : CptIso c c)
    (hG' : ∀ t : Spec (CommRingCat.of K) ⟶ B, PBCGood Λ' c.fbar (kPt t))
    (hG : ∀ t : Spec (CommRingCat.of K) ⟶ B, PBCGood Λ c.fbar (kPt t))
    {W' : WeilSh Λ' d.eX} {W : WeilSh Λ d.eX} (red : WeilHom Λ' W' (resW φ W)) [Epi red.a]
    (q r : ℕ) (s : Spec (CommRingCat.of K) ⟶ B) (h : IsPtOver (sigK τ) d.eB r s)
    (hb : Function.Bijective (resH φ _ (fibSh c (kPt s) Λ W.G) q))
    (h0 : IsZero (((kPt s).stalkF Λ').obj ((c.Rshriek Λ' (q + 1)).obj (kernel red.a))))
    (n : ℕ)
    (eM' : ToType (((kPt s).stalkF Λ').obj ((c.Rshriek Λ' q).obj W'.G)) ≃ₗ[Λ'] (Fin n → Λ'))
    (eM : ToType (((kPt s).stalkF Λ).obj ((c.Rshriek Λ q).obj W.G)) ≃ₗ[Λ] (Fin n → Λ)) :
    (letI := φ.toAlgebra
     Function.Bijective (tensLvl φ (lvl c (kPt s) φ (hG' s) (hG s) (K := W.G) red.a q hb)
        (lvl_smul c (kPt s) φ (hG' s) (hG s) red.a q hb))) ∧
    ∀ y : ToType (((kPt s).stalkF Λ').obj ((c.Rshriek Λ' q).obj W'.G)),
      lvl c (kPt s) φ (hG' s) (hG s) (K := W.G) red.a q hb ((arithPt τ d.eB (rshriekW d q W') r s h).hom y) =
        (arithPt τ d.eB (rshriekW d q W) r s h).hom (lvl c (kPt s) φ (hG' s) (hG s) (K := W.G) red.a q hb y) := by
  sorry
