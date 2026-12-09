-- Prove2me | Theorems.hex_76.hex_bf.Thm_RamanujanPetersson_EtPD2A_absTrace_bijective_of_open
-- name    : RamanujanPetersson.EtPD2A.absTrace_bijective_of_open
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T08:10:51.305294+00:00
-- url     : https://prove2.me/theorems/76bf4cb9-ecc1-58f4-84ab-65a954feb162
-- title:
--   Trace on compactly supported cohomology of an open curve in the affine line: $H^2_c(U_s, \Lambda(1)) \to \Lambda$ is bijective when the fibre $U_s$ is nonempty
-- statement:
--   Let $K$ be an algebraically closed field of exponential characteristic $p$, $\ell$ a prime with $\ell \neq 0$ in $K$, $m \ge 0$, and $\Lambda$ a finite (noetherian) commutative ring with $\ell^m \cdot \Lambda = 0$. Write $\Lambda(1)$ for the constant étale sheaf with value $\Lambda \otimes_{\mathbb{Z}} \mu_{\ell^m}(K)$. Let $S$ be a noetherian scheme with a morphism $g_S\colon S \to \operatorname{Spec} K$ locally of finite type, $\mathbb{A}^1_S = \mathbb{A}^1_K \times_K S$ with projection $\mathrm{pr}\colon \mathbb{A}^1_S \to S$, and $\iota\colon U \to \mathbb{A}^1_S$ an open immersion. Let $s\colon \operatorname{Spec} \Omega \to S$ be a geometric point ($\Omega$ separably closed) that is $K$-rational, i.e. $g_S \circ s\colon \operatorname{Spec}\Omega \to \operatorname{Spec} K$ is an isomorphism, and let $U_s$ and $\mathbb{A}^1_s$ be the fibres over $s$; assume $U_s \neq \emptyset$.
--
--   Compactly supported cohomology is computed with the compactification $\mathbb{A}^1_S \subset \mathbb{P}^1_S \to S$ and its fibre over $s$: $H^q_c(U_s, F) = H^q(\mathbb{P}^1_s, i_* j_! F)$ for the open immersion $j\colon U_s \to \mathbb{A}^1_s$ followed by $\mathbb{A}^1_s \subset \mathbb{P}^1_s$. The **absolute trace** of $U_s$ is the composite
--
--   $$\operatorname{tr}_{U_s}\colon H^2_c(U_s, \Lambda(1)) \longrightarrow H^2_c(\mathbb{A}^1_s, \Lambda(1)) \xrightarrow{\ \sim\ } (R^2 \mathrm{pr}_! \Lambda(1))_s \xrightarrow{\ \sim\ } (\Lambda_S)_s = \Lambda$$
--
--   of the extension-by-zero map along $U_s \subseteq \mathbb{A}^1_s$, the inverse of the proper base change isomorphism at $s$, and the stalk at $s$ of the relative trace isomorphism $R^2 \mathrm{pr}_! \Lambda(1) \cong \Lambda_S$ of $\mathbb{A}^1_S$ (the base change along $g_S$ of the trace $R^2 \mathrm{pr}_! \Lambda(1) \cong \Lambda$ of $\mathbb{A}^1_K$).
--
--   Then $\operatorname{tr}_{U_s}$ is bijective. Since the last two maps are isomorphisms, the content is that removing the finitely many closed points of $\mathbb{A}^1_s \setminus U_s$ does not change $H^2_c$: extension by zero $H^2_c(U_s, \Lambda(1)) \to H^2_c(\mathbb{A}^1_s, \Lambda(1))$ is bijective (the excision sequence, with $H^1_c$ and $H^2_c$ of a finite set of points equal to $0$), together with proper base change for $\mathbb{P}^1_S \to S$.
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_EtPD2A_014`, whose import closure is a library of étale sheaf theory on schemes built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects in the statement are: `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `A1.toSpecK K : A1 K ⟶ Spec K` with `A1 K = Spec (CommRingCat.of K[X])`, so `pullback (A1.toSpecK K) gS` is $\mathbb{A}^1_S$; `GeomPt S` = a separably closed field `s.Ω` with `s.pt : Spec s.Ω ⟶ S`, and `[IsIso (s.pt ≫ gS)]` says $s$ is $K$-rational; `Cpt f` = a compactification of `f : X ⟶ B` (an open immersion `j : X ⟶ Z`, a closed immersion `i : Z ⟶ P` and a proper `fbar : P ⟶ B` with `j ≫ i ≫ fbar = f`); `A1.cptOver K gS` = the base change along `gS` of the compactification `A1 K ⟶ P1 K ⟶ Spec K` of the affine line by the projective line; `openCpt c ι` = the compactification of `ι ≫ f` with the same `P`, `Z`, `i`, `fbar` and open immersion `ι ≫ c.j`; `fibCpt c s` = the base change of `c` to `s` (on `cptXs c s`, the fibre of `X` over `s`, with `cptιX c s : cptXs c s ⟶ X`), so `[Nonempty (cptXs (openCpt (A1.cptOver K gS) ι) s)]` says $U_s \neq \emptyset$; `c.Hc Λ Set.univ F q` = `Abelian.Ext` of degree $q$ from the constant sheaf $\Lambda_P$ to $i_* j_! F$ (`j_!` = the left adjoint `lsh` of the restriction along the open immersion); `pull f Λ` = the sheaf pullback $f^*$; `tw K Λ (l ^ m) X 1` = $\Lambda(1)$ = the constant sheaf with value `Λ ⊗[ℤ] Additive (rootsOfUnity (l ^ m) K)`; `trAbs K Λ p l hl m hΛ gS ι s` = the composite above: `HmapF (fibForget ...) 2` (degree-2 map induced by extension by zero from $U_s$ to $\mathbb{A}^1_s$, after `twPull`, the identification $\iota^*\Lambda(1) \cong \Lambda(1)$), then `pbcHcSymmF` (inverse proper base change $H^2_c(\mathbb{A}^1_s, -) \cong (R^2 \mathrm{pr}_! -)_s$), then the stalk at `s` of `(A1.rTr K Λ p l hl m hΛ gS).hom : R^2 pr_! Λ(1) ⟶ Λ_S`, then `unitStalkEquiv : (Λ_S)_s ≃ Λ`. The trace isomorphism `A1.rTr` is built from the trace of $\mathbb{A}^1_K$ by proper base change along `gS`. The hypotheses `[ExpChar K p] [PerfectRing K p]` hold for every algebraically closed `K` with its exponential characteristic. The statement is not vacuous: all hypotheses hold for $S = \operatorname{Spec} K$, $g_S = \mathrm{id}$, $U = \mathbb{A}^1_S$ and $s$ the identity geometric point of $\operatorname{Spec} K$.
-- source:
--   SGA 4, Exposé XVIII, §2 (the trace morphism) and Exposé XVII, §5 (cohomology with proper support, proper base change); SGA 4 1/2, [Arcata] and [Cycle], §2 (the trace for curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture (1988), Chapter I, §8 and Chapter II, §1; lemma T' (EtPD2-A) of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_b9.hex_c0.Def_RPLib_FX_EtPD2A_014
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPD2A

theorem RamanujanPetersson.EtPD2A.absTrace_bijective_of_open
    (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
    (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
    (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType gS] {U : Scheme.{0}} (ι : U ⟶ pullback (A1.toSpecK K) gS) [IsOpenImmersion ι]
    (s : GeomPt S) [IsIso (s.pt ≫ gS)] [Nonempty (cptXs (openCpt (A1.cptOver K gS) ι) s)] :
    Function.Bijective (trAbs K Λ p l hl m hΛ gS ι s) := by
  sorry
