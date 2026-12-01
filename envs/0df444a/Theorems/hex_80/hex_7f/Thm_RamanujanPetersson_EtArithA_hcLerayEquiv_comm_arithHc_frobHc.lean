-- Prove2me | Theorems.hex_80.hex_7f.Thm_RamanujanPetersson_EtArithA_hcLerayEquiv_comm_arithHc_frobHc
-- name    : RamanujanPetersson.EtArithA.hcLerayEquiv_comm_arithHc_frobHc
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-11-30T21:04:02.500979+00:00
-- url     : https://prove2.me/theorems/807f54b7-4813-598c-95e7-b5d11be19744
-- title:
--   Frobenius on compactly supported étale cohomology of Weil sheaves commutes with the one-row Leray isomorphism $H^m_c(Y, R^i f_! G) \cong H^{m+i}_c(X_0 \times_S Y, G)$
-- statement:
--   All sheaves are étale sheaves of $\Lambda$-modules, for a commutative ring $\Lambda$. A compactification $c$ of a morphism of schemes $f\colon X \to B$ is an open immersion $j\colon X \to Z$, a closed immersion $i\colon Z \to P$ and a proper morphism $\bar f\colon P \to B$ with $\bar f \circ i \circ j = f$. It defines $R^q f_! G = R^q \bar f_*(i_* j_! G)$ and $H^n_c(X, G) = H^n(P, i_* j_! G) = \operatorname{Ext}^n(\Lambda_P, i_* j_! G)$ (cohomology of the proper scheme $P$; when $B$ is the spectrum of a separably closed field this is the usual cohomology with compact supports). An automorphism $\sigma$ of $c$ is a quadruple of automorphisms $\sigma_X, \sigma_B, \sigma_Z, \sigma_P$ of $X, B, Z, P$ commuting with $j$, $i$ and $\bar f$ (for example the automorphisms of $\mathbb{A}^1_K \subset \mathbb{P}^1_K \to \operatorname{Spec} K$ induced by a field automorphism $\tau$ of $K$ acting on coefficients).
--
--   A Weil sheaf on $(X, \sigma_X)$ is a pair $(G, \varphi)$ of a sheaf $G$ on $X$ and an isomorphism $\varphi\colon \sigma_X^* G \xrightarrow{\sim} G$. Its arithmetic Frobenius on $H^n_c(X, G)$ is the composite $F_{\mathrm{ar}}\colon H^n_c(X, G) \xrightarrow{\ \sigma^*\ } H^n_c(X, \sigma_X^* G) \xrightarrow{\ \varphi\ } H^n_c(X, G)$, where $\sigma^*$ is pullback along $\sigma_P$ followed by the canonical isomorphism $\sigma_P^*\, i_* j_! \cong i_* j_!\, \sigma_X^*$; the geometric Frobenius is its inverse $F = F_{\mathrm{ar}}^{-1}$. For each $q$, $R^q f_! G$ is a Weil sheaf on $(B, \sigma_B)$ through the base change isomorphism $\sigma_B^* R^q f_! G \cong R^q f_!\, \sigma_X^* G$ of the compactification followed by $R^q f_!(\varphi)$.
--
--   Let $S$ be a scheme, $f_0\colon X_0 \to S$ and $g\colon Y \to S$ morphisms with compactifications $c_0 = (X_0 \to Z_0 \to P_0 \to S)$ and $d = (Y \to Z \to P \to S)$, and let $\sigma_0$, $\sigma_d$ be automorphisms of $c_0$ and $d$ that induce the same automorphism $\sigma_S$ of $S$, with $\sigma_S \circ g = g \circ \sigma_{d,Y}$. Put $X = X_0 \times_S Y$ and let $f\colon X \to Y$ be the second projection. Then $f$ has the base-changed compactification $X \to Z_0 \times_S Y \to P_0 \times_S Y \to Y$, with the automorphism $\sigma_X = \sigma_{0} \times_{\sigma_S} \sigma_{d,Y}$ lying over $\sigma_{d,Y}$, which computes $R^q f_!$; and $X \to S$ has the product compactification $X \to Z_0 \times_S Z \to P_0 \times_S P$, with the automorphism $\sigma_0 \times_{\sigma_S} \sigma_d$, which computes $H^n_c(X, -)$. Assume that $Z$ is locally of finite type over a field $K$, and that for every closed point $z \in Z$ outside the image of $Y$ the projection $P_0 \times_S Z \to Z$ satisfies proper base change at the geometric point $\bar z$ over $z$ (given by a separable closure of $\kappa(z)$) in the following form: writing $Q = P_0 \times_S Z$ and $Q_{\bar z}$ for its geometric fibre, the base change map $\varinjlim_V H^0(Q \times_Z V, G) \to H^0(Q_{\bar z}, G|_{Q_{\bar z}})$ (colimit over the étale neighbourhoods $V$ of $\bar z$) is surjective for every sheaf $G$ on $Q$, and $H^{q+1}(Q_{\bar z}, I|_{Q_{\bar z}}) = 0$ for every injective sheaf $I$ on $Q$ and every $q \ge 0$.
--
--   Let $(G, \varphi)$ be a Weil sheaf on $(X, \sigma_X)$ and $i \ge 0$ such that $R^q f_! G = 0$ for every $q \ne i$, so that the compact Leray spectral sequence $H^a_c(Y, R^b f_! G) \Rightarrow H^{a+b}_c(X, G)$ has a single row and gives isomorphisms $L\colon H^m_c(Y, R^i f_! G) \xrightarrow{\sim} H^{m+i}_c(X, G)$ for all $m \ge 0$. Then $L$ is compatible with Frobenius: for every $m$ and every $x \in H^m_c(Y, R^i f_! G)$, where $R^i f_! G$ carries its induced Weil structure on $(Y, \sigma_{d,Y})$,
--
--   $$L(F_{\mathrm{ar}}(x)) = F_{\mathrm{ar}}(L(x)) \quad\text{and}\quad L(F(x)) = F(L(x)).$$
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_EtArithA_015`, whose import closure is a library of étale sheaf theory on schemes built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects in the statement are: `EtSh Λ X` = sheaves on the small étale site of `X` with values in `ModuleCat Λ`; `Cpt f` = a compactification (fields `j`, `i`, `fbar`, `Z`, `P`); `Cpt.Rshriek c Λ q = c.ext Λ ⋙ (push c.fbar Λ).rightDerived q` with `c.ext Λ = lsh c.j Λ ⋙ push c.i Λ` ($i_* j_!$; `lsh` is the left adjoint of the restriction, `push` the direct image); `Cpt.Hc c Λ Set.univ F n` = `Abelian.Ext` of degree `n` from the constant sheaf $\Lambda_P$ to $i_* j_!$ of `F` (cut to `Set.univ`); `CptIso c c` = an automorphism of the compactification (fields `eX`, `eB`, `eZ`, `eP` with commutation equations); `Cpt.baseChange` and `Cpt.prod` = the base-changed and product compactifications; `cptIsoBC d0 dd.eX hg` and `cptIsoProd d0 dd hB` = the induced automorphisms $\sigma_X$ and $\sigma_0 \times \sigma_d$; `WeilSh Λ σ` = Weil sheaves (fields `G`, `φ`); `rshriekW` = $R^i f_!$ with its Weil structure (built from the base change isomorphism `cptTr`); `arithHc` = $F_{\mathrm{ar}}$ and `frobHc := (arithHc ..).symm` = $F$; `hcLerayEquiv c0 d gZ hP G i hF m` = the one-row Leray isomorphism $L$ (the composite of $H^m_c(Y, R^i f_! G) \cong H^m(P, R^i \pi_* (i_* j_! G))$, from proper base change along the boundary, and the degenerate Leray spectral sequence of $\pi\colon P_0 \times_S P \to P$). The hypothesis `hP` is `PBCGood Λ (prZ c0 d) (geomPtAt x)` for closed points `x` of `Z` outside the range of `d.j`, where `prZ c0 d : P_0 ×_S Z ⟶ Z` is the projection and `geomPtAt x` the geometric point over `x`; `PBCGood` is the conjunction of the degree-0 surjectivity and the fibre vanishing described above. `hF` is `IsZero (R^q f_! G)` for `q ≠ i`. `hB : d0.eB = dd.eB` says the two automorphisms induce the same automorphism of `S`, and `hg : g ≫ d0.eB.hom = dd.eX.hom ≫ g` is the equivariance of `g`. The two conjuncts are the statements for $F_{\mathrm{ar}}$ and for $F$. The statement is not vacuous: Weil sheaves exist for every $\sigma$ (for instance a constant sheaf with its canonical $\varphi$, `constW`); `hP` holds whenever `d.j` is surjective (for example when $Y$ is proper over $S$ and $Z = Y$); `hF` holds with $i = 0$ for every sheaf when $c_0$ is the identity compactification of $\mathrm{id}_S$, since $f$ is then an isomorphism; and the cohomology groups are not trivial in general (for $X = Z = P = B$ and the identity compactification, $H^0_c(X, \Lambda_X) = \operatorname{Hom}(\Lambda_X, \Lambda_X)$ contains the identity, which is nonzero when $X$ is nonempty and $\Lambda \neq 0$).
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1 (Weil sheaves) and §1.4; SGA 4, Exposé XVII, §5.1 (Rf_!, Leray spectral sequence with compact supports); SGA 4 1/2, [Rapport] §1-2 (Frobenius on cohomology with compact supports); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Chapter I §8 and Chapter II

import Mathlib
import Definitions.hex_07.hex_5a.Def_RPLib_FX_EtArithA_015

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open AlgebraicGeometry CategoryTheory Limits
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

theorem RamanujanPetersson.EtArithA.hcLerayEquiv_comm_arithHc_frobHc
    {Λ : Type u} [CommRing Λ] {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
    (d0 : CptIso c0 c0) (dd : CptIso d d) (hB : d0.eB = dd.eB) (hg : g ≫ d0.eB.hom = dd.eX.hom ≫ g)
    {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (i : ℕ) (W : WeilSh Λ (cptIsoBC d0 dd.eX hg).eX)
    (hF : ∀ q : ℕ, q ≠ i → IsZero (((c0.baseChange g).Rshriek Λ q).obj W.G)) (m : ℕ)
    (x : d.Hc Λ Set.univ (rshriekW (cptIsoBC d0 dd.eX hg) i W).G m) :
    hcLerayEquiv c0 d gZ hP W.G i hF m (arithHc dd (rshriekW (cptIsoBC d0 dd.eX hg) i W) m x) =
        arithHc (cptIsoProd d0 dd hB) W (m + i) (hcLerayEquiv c0 d gZ hP W.G i hF m x) ∧
      hcLerayEquiv c0 d gZ hP W.G i hF m (frobHc dd (rshriekW (cptIsoBC d0 dd.eX hg) i W) m x) =
        frobHc (cptIsoProd d0 dd hB) W (m + i) (hcLerayEquiv c0 d gZ hP W.G i hF m x) := by
  sorry
