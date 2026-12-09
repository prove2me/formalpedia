-- Prove2me | Theorems.hex_94.hex_b8.Thm_RamanujanPetersson_EtH2W_subsingleton_hc_two_affineLine_of_wildAtInfty
-- name    : RamanujanPetersson.EtH2W.subsingleton_hc_two_affineLine_of_wildAtInfty
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:16:43.312962+00:00
-- url     : https://prove2.me/theorems/94b8fa7a-0c6a-5e64-b87e-f5c3e00722b9
-- title:
--   $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ whose generic stalk has no nonzero vector fixed by the wild inertia at $\infty$, $k$ an algebraic closure of a finite field
-- statement:
--   Let $\mathbb{F}$ be a finite field and let $k$ be an algebraically closed field that is algebraic over $\mathbb{F}$ (so $k$ is an algebraic closure of $\mathbb{F}$; let $p$ be its characteristic). Let $\ell$ be a prime with $\ell \neq 0$ in $k$, let $m \ge 0$, and let $\Lambda$ be a commutative ring with $\ell^m \cdot \Lambda = 0$. Let $\mathbb{A}^1_k = \operatorname{Spec} k[X]$, with the open immersion $j\colon \mathbb{A}^1_k \to \mathbb{P}^1_k$, and let $G$ be a lisse sheaf of $\Lambda$-modules on the small étale site of $\mathbb{A}^1_k$: for every point $x$ of $\mathbb{A}^1_k$ there are an étale morphism $U \to \mathbb{A}^1_k$, a point $v \in U$ over $x$ and a finitely generated $\Lambda$-module $M$ such that $G|_U$ is isomorphic to the constant sheaf $M_U$.
--
--   Let $K = k(X)$ be the function field, $\bar\eta$ the geometric generic point given by a separable closure $K^{\mathrm{sep}}$ of $K$, and $G_{\bar\eta}$ the generic stalk with its action of $\operatorname{Gal}(K^{\mathrm{sep}}/K)$. The wild inertia at $\infty$ is taken on the chart of $\mathbb{P}^1_k$ at $\infty$: $\operatorname{Spec} k[Y]$ with $Y = 1/X$ and $\infty = \{Y = 0\}$, which has the same function field; the generic Galois groups of the two charts are identified through their overlap. Let $\Omega$ be a separable closure of $k(Y)$ and let $Q$ be a prime of the integral closure of $k[Y]$ in $\Omega$ lying over $\infty$. For every finite Galois extension $L$ of $k(Y)$ inside $\Omega$ let $W_L(Q) \subseteq \operatorname{Gal}(L/k(Y))$ be the first lower ramification group $G_1$ (the wild inertia group) of the prime $Q \cap L$ of the integral closure of $k[Y]$ in $L$, and let the absolute wild inertia group be
--
--   $$P_\infty(Q) = \{\sigma \in \operatorname{Gal}(\Omega/k(Y)) : \sigma|_L \in W_L(Q) \text{ for every finite Galois } L\}.$$
--
--   Assume that $G$ is totally wild at $\infty$: for every such $Q$, the only vector of $G_{\bar\eta}$ fixed by $P_\infty(Q)$ is $0$. Then
--
--   $$H^2_c(\mathbb{A}^1_k, G) = 0,$$
--
--   where cohomology with compact supports is computed through the compactification $\mathbb{A}^1_k \subset \mathbb{P}^1_k \to \operatorname{Spec} k$: $H^n_c(\mathbb{A}^1_k, G) = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1_k}, j_! G)$, with $j_!$ the extension by zero.
--
--   (Classically $H^2_c(\mathbb{A}^1_k, G)$ is the Tate-twisted coinvariants of $G_{\bar\eta}$ under the geometric fundamental group, and these vanish once the pro-$p$ wild inertia group at $\infty$, whose order is invertible in $\Lambda$, has no nonzero invariants. The standard example is the Artin-Schreier sheaf $\mathcal{L}_\psi(f)$ for $f \in k[X]$ of degree prime to $p$ and $\psi$ an additive character of $\mathbb{F}$ with $\psi(a) - 1$ a unit for some $a$, which gives $H^2_c(\mathbb{A}^1_k, \mathcal{L}_\psi(f)) = 0$; the hypothesis fails for constant sheaves, for which $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$.)
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_EtH2W_027`, whose import closure is a library of étale sheaf theory on schemes, curves and ramification groups built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects in the statement are: `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `A1 k` = `Spec (CommRingCat.of (Polynomial k))`; `IsLisse Λ G` = `∀ x, ∃ (U : X.Etale) (v : U.left), U.hom v = x ∧ ∃ M : ModuleCat Λ, Module.Finite Λ M ∧ Nonempty ((pull U.hom Λ).obj G ≅ constSh Λ U.left M)`, where `pull f Λ` is the sheaf pullback along the induced functor of small étale sites and `constSh` the constant sheaf; `A1.cpt k` = the compactification of `A1 k ⟶ Spec k` by the open chart `A1 k ⟶ P1 k` of the projective line (closed immersion the identity of `P1 k`, proper map `P1 k ⟶ Spec k`), and `(A1.cpt k).Hc Λ Set.univ G 2` is `Abelian.Ext` of degree $2$ from the constant sheaf $\Lambda_{\mathbb{P}^1_k}$ to $j_! G$ (`j_!` = the left adjoint of the restriction along the open immersion), so `Subsingleton` of it says $H^2_c(\mathbb{A}^1_k, G) = 0$. The hypothesis `WGen k G` is: for every prime `Q` of `integralClosure k[X] (GenPt.genS k[X]).Ω` (here `k[X]` is the chart at $\infty$, with coordinate $Y = 1/X$ in the notation above, and `(GenPt.genS A).Ω` is a separable closure of the fraction field of `A`) with `Q.comap (algebraMap _ _) = (tInf k).asIdeal` (`tInf k` = the point $\infty$ of that chart), every `v` in the generic stalk `stalk Λ G (GenBr.genPt k[X])` (the stalk at the geometric point given by a separable closure of the residue field of the generic point) that is fixed by `galRep Λ G _ (thInf k π)` for all `π ∈ AbsWild.PwT k (tInf k) _ Q _ _` is zero. Here `galRep` is the Galois action on the stalk, `thInf k` = `GenTr.thetaP1 (chartA1 k) (P1.infPt k)` is the identification of the generic Galois groups of the chart at $\infty$ and of `A1 k` through their overlap, and `AbsWild.PwT` is $P_\infty(Q)$: the preimage, under the identification `conjK` of the generic Galois group with `Gal(Ω / Frac k[X])`, of `Pw0 = ⨅ L, (W L).comap (rst L)` over the finite Galois subextensions `L`, where `rst L` is restriction to `L` and `W L` the image in `Gal(L/K)` of the lower ramification group $G_1$ (`ramFn.lower 1`) of the inertia group of `Q ∩ L`. The finite field is `Fq` (`[Fintype Fq]`) and `k` is algebraic over it (`[Algebra.IsAlgebraic Fq k]`). The statement is not vacuous: $k$ = `AlgebraicClosure (ZMod 2)`, $\ell = 3$, $\Lambda = \mathbb{Z}/3$ and $G = \mathcal{L}_\psi(X)$ for the character $\psi(1) = -1$ of $\mathbb{F}_2$ satisfy all hypotheses (the library proves that $\mathcal{L}_\psi(f)$ is lisse and satisfies `WGen` whenever $\deg f \ge 1$, $p \nmid \deg f$ and $\psi(a) - 1$ is a unit for some $a$), and the hypothesis `WGen` excludes the constant sheaf $\Lambda$, whose $H^2_c$ is $\Lambda \neq 0$.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques, §3 (the sheaves L_psi(f) and the vanishing of H^2_c); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks, wild inertia, H^2_c as coinvariants); SGA 4, Exposé XVIII (trace map, H^2_c of curves); lemma H2W of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_fb.hex_0d.Def_RPLib_FX_EtH2W_027
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W

theorem RamanujanPetersson.EtH2W.subsingleton_hc_two_affineLine_of_wildAtInfty
    (Fq : Type) [Field Fq] [Fintype Fq] (k : Type) [Field k] [IsAlgClosed k] [Algebra Fq k]
    [Algebra.IsAlgebraic Fq k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0)
    (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) (hW : WGen k G) :
    Subsingleton ((A1.cpt k).Hc Λ Set.univ G 2) := by
  sorry
