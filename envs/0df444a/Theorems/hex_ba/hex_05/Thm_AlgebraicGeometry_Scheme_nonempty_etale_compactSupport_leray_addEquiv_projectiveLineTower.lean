-- Prove2me | Theorems.hex_ba.hex_05.Thm_AlgebraicGeometry_Scheme_nonempty_etale_compactSupport_leray_addEquiv_projectiveLineTower
-- name    : AlgebraicGeometry.Scheme.nonempty_etale_compactSupport_leray_addEquiv_projectiveLineTower
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-11-30T14:48:06.338563+00:00
-- url     : https://prove2.me/theorems/ba055452-4459-54d0-83a8-37570a395aac
-- title:
--   One-row Leray isomorphism for étale cohomology with compact supports: $H^k_c(Y, R^r f_! F) \cong H^{k+r}_c(X_0 \times_S Y, F)$ when $R^q f_! F = 0$ for $q \ne r$
-- statement:
--   Let $K$ be an algebraically closed field, let $\ell$ be a prime different from the characteristic of $K$, and let $\Lambda$ be a finite commutative ring with $\ell^m \cdot \Lambda = 0$ for some $m \ge 0$. Let $S$ be a noetherian scheme locally of finite type over $K$. Let $\bar f_0\colon P_0 = T_n \to S$ be the iterated relative projective line: $T_0 = \mathbb{P}^1_K \times_K S$ and $T_{k+1} = \mathbb{P}^1_K \times_K T_k$, so $T_n \cong (\mathbb{P}^1_K)^{n+1} \times_K S$ and $\bar f_0$ is proper. Let $X_0$ be a locally closed subscheme of $T_n$, presented as an open immersion $j_0\colon X_0 \to Z_0$ followed by a closed immersion $i_0\colon Z_0 \to T_n$, and let $f_0 = \bar f_0 \circ i_0 \circ j_0\colon X_0 \to S$. Let $Y$ be an $S$-scheme with a compactification over $S$: an open immersion $j\colon Y \to Z$, a closed immersion $i\colon Z \to P$ and a proper morphism $p\colon P \to S$, with $g = p \circ i \circ j\colon Y \to S$. Put $X = X_0 \times_S Y$ and let $f\colon X \to Y$ be the second projection.
--
--   All sheaves are étale sheaves of $\Lambda$-modules; $j_!$ denotes extension by zero (the left adjoint of the restriction $j^*$) and $\Lambda_W$ the constant sheaf on $W$. Cohomology with compact supports (relative to $S$) is computed through the compactifications: for a sheaf $G$ on $Y$ put $H^k_c(Y, G) = H^k(P, i_* j_! G) = \operatorname{Ext}^k(\Lambda_P, i_* j_! G)$; for a sheaf $F$ on $X$ use the product compactification $X \xrightarrow{j_P} Z_0 \times_S Z \xrightarrow{i_P} T_n \times_S P$ ($j_P = j_0 \times j$, $i_P = i_0 \times i$; $T_n \times_S P$ is proper over $S$) and put $H^k_c(X, F) = \operatorname{Ext}^k(\Lambda_{T_n \times_S P}, i_{P*} j_{P!} F)$. The higher direct images with compact supports of $f$ use the base-changed compactification $X \xrightarrow{j_B} Z_0 \times_S Y \xrightarrow{i_B} T_n \times_S Y \xrightarrow{\bar f_B} Y$ ($j_B = j_0 \times 1$, $i_B = i_0 \times 1$, $\bar f_B$ the proper second projection): $R^q f_! F = R^q \bar f_{B*}(i_{B*} j_{B!} F)$. When $S$ is proper over $K$ (for example $S = \operatorname{Spec} K$) these are the usual compactly supported cohomology groups.
--
--   Let $F$ be an étale sheaf of $\Lambda$-modules on $X$ and $r \ge 0$ such that $R^q f_! F = 0$ for every $q \ne r$. Then for every $k \ge 0$ there is an isomorphism of abelian groups
--
--   $$H^k_c(Y, R^r f_! F) \;\cong\; H^{k+r}_c(X, F).$$
--
--   This is the Leray spectral sequence for cohomology with compact supports, $E_2^{a,b} = H^a_c(Y, R^b f_! F) \Rightarrow H^{a+b}_c(X, F)$ (from $R(g \circ f)_! = Rg_! \circ Rf_!$), in the case where it is concentrated in the single row $b = r$ and therefore degenerates. No constructibility of $F$ is assumed, and $Y$ is an arbitrary $S$-scheme admitting a compactification over $S$.
--
--   **Formalization Note**: $\mathbb{P}^1_K$ is `Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)` (grading `MvPolynomial.gradedAlgebra`, a local instance in the preamble) with structure map `π` pinned by `hπ` to `Proj.toSpecZero _ ≫ Spec.map (algebraMap K _)`. The structure map of $S$ is `gS : S ⟶ Spec K`. The tower is `T : ℕ → Σ Y : Scheme, Y ⟶ S` with `T k = ⟨T_k, structure map⟩`, pinned by `hT0 : T 0 = ⟨pullback π gS, pullback.snd π gS⟩` and `hTs : T (k + 1) = ⟨pullback π ((T k).2 ≫ gS), pullback.snd π ((T k).2 ≫ gS) ≫ (T k).2⟩`, so `T` is uniquely determined and $\bar f_0$ = `(T n).2`. The maps $f_0$ and $g$ are pinned by `hf₀ : f₀ = j₀ ≫ i₀ ≫ (T n).2` and `hg : g = j ≫ i ≫ p`, and $X$ = `pullback f₀ g`. The maps `jB`, `iB`, `jP`, `iP` are determined by their two projections (`hjB`, `hiB`, `hjP`, `hiP`: e.g. `jB ≫ pullback.fst = pullback.fst ≫ j₀` and `jB ≫ pullback.snd = pullback.snd`), so each is the unique induced map of pullbacks; their instance arguments (`IsOpenImmersion jB`, `IsClosedImmersion iB`, ...) are true for these maps. Étale sheaves are `CategoryTheory.Sheaf W.smallEtaleTopology (ModuleCat.{0} Λ)`. The functors of small étale sites are pinned by equations: `EB`, `EiB`, `Ei`, `EiP` to `MorphismProperty.Over.pullback` along $\bar f_B$ = `pullback.snd (T n).2 g`, $i_B$, $i$ and $i_P$, and `EjB`, `Ej`, `EjP` to `MorphismProperty.Over.map` (composition with the étale maps $j_B$, $j$, $j_P$). Then direct images are `sheafPushforwardContinuous` of these functors; $R^q \bar f_{B*}$ is `Functor.rightDerived q` (Mathlib's injective resolutions); extensions by zero are `sheafPullback` of the `Over.map` functors (left adjoint of restriction). Cohomology is `Abelian.Ext` from the constant sheaf `(constantSheaf _ _).obj (ModuleCat.of Λ Λ)`, so the conclusion is `Nonempty (Ext^k(Λ_P, i_* j_! R^r f_! F) ≃+ Ext^(k+r)(Λ_{T_n ×_S P}, i_{P*} j_{P!} F))`; hypothesis `hF` is `IsZero (R^q f_! F)` for `q ≠ r`. The instance arguments (continuity of the functors for the étale topologies, additivity of $\bar f_{B*}$, existence of the left adjoints $j_!$) supply facts that Mathlib does not yet register as instances; they are Prop-valued and true, so they do not weaken the statement. Finiteness of $\Lambda$ is the explicit hypothesis `hΛfin`. The option `backward.isDefEq.respectTransparency.types false` lets Mathlib find `MorphismProperty.HasPullbacksAlong @Etale` for the pullback functors. The statement is not vacuous: $S = Y = Z = P = \operatorname{Spec} K$ with identity maps, the tower defined by the two recursion equations, $X_0 = Z_0 = T_n$ with $j_0 = i_0 = \mathrm{id}$, the induced maps of pullbacks, and $F = 0$ satisfy every hypothesis, for every $n$, $r$ and $k$.
-- source:
--   A. Grothendieck, M. Artin, J.-L. Verdier, SGA 4, Exposé XVII, §5.1 (Rf_! and its composition, Leray spectral sequence with compact supports); P. Deligne, SGA 4 1/2, [Arcata]; J. S. Milne, Étale Cohomology, Chapter VI, §3

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicGeometry CategoryTheory Limits

theorem AlgebraicGeometry.Scheme.nonempty_etale_compactSupport_leray_addEquiv_projectiveLineTower
    (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] (hΛfin : Finite Λ)
    (l : ℕ) (hl : l.Prime) (hlK : (l : K) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (S : Scheme.{0}) [IsNoetherian S] (gS : S ⟶ Spec (.of K)) [LocallyOfFiniteType gS]
    (π : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ⟶ Spec (.of K))
    (hπ : π = Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0))))
    (T : ℕ → Σ Y : Scheme.{0}, Y ⟶ S)
    (hT0 : T 0 = ⟨pullback π gS, pullback.snd π gS⟩)
    (hTs : ∀ k, T (k + 1) =
      ⟨pullback π ((T k).2 ≫ gS), pullback.snd π ((T k).2 ≫ gS) ≫ (T k).2⟩)
    (n : ℕ) {X₀ Z₀ : Scheme.{0}} (j₀ : X₀ ⟶ Z₀) [IsOpenImmersion j₀]
    (i₀ : Z₀ ⟶ (T n).1) [IsClosedImmersion i₀] (f₀ : X₀ ⟶ S) (hf₀ : f₀ = j₀ ≫ i₀ ≫ (T n).2)
    {Y Z P : Scheme.{0}} (j : Y ⟶ Z) [IsOpenImmersion j] (i : Z ⟶ P) [IsClosedImmersion i]
    (p : P ⟶ S) [IsProper p] (g : Y ⟶ S) (hg : g = j ≫ i ≫ p)
    (jB : pullback f₀ g ⟶ pullback (i₀ ≫ (T n).2) g) [IsOpenImmersion jB]
    (hjB : jB ≫ pullback.fst (i₀ ≫ (T n).2) g = pullback.fst f₀ g ≫ j₀ ∧
      jB ≫ pullback.snd (i₀ ≫ (T n).2) g = pullback.snd f₀ g)
    (iB : pullback (i₀ ≫ (T n).2) g ⟶ pullback (T n).2 g) [IsClosedImmersion iB]
    (hiB : iB ≫ pullback.fst (T n).2 g = pullback.fst (i₀ ≫ (T n).2) g ≫ i₀ ∧
      iB ≫ pullback.snd (T n).2 g = pullback.snd (i₀ ≫ (T n).2) g)
    (jP : pullback f₀ g ⟶ pullback (i₀ ≫ (T n).2) (i ≫ p)) [IsOpenImmersion jP]
    (hjP : jP ≫ pullback.fst (i₀ ≫ (T n).2) (i ≫ p) = pullback.fst f₀ g ≫ j₀ ∧
      jP ≫ pullback.snd (i₀ ≫ (T n).2) (i ≫ p) = pullback.snd f₀ g ≫ j)
    (iP : pullback (i₀ ≫ (T n).2) (i ≫ p) ⟶ pullback (T n).2 p) [IsClosedImmersion iP]
    (hiP : iP ≫ pullback.fst (T n).2 p = pullback.fst (i₀ ≫ (T n).2) (i ≫ p) ≫ i₀ ∧
      iP ≫ pullback.snd (T n).2 p = pullback.snd (i₀ ≫ (T n).2) (i ≫ p) ≫ i)
    (EB : Y.Etale ⥤ (pullback (T n).2 g).Etale)
    (hEB : EB = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) (pullback.snd (T n).2 g))
    [EB.IsContinuous Y.smallEtaleTopology (pullback (T n).2 g).smallEtaleTopology]
    [(EB.sheafPushforwardContinuous (ModuleCat.{0} Λ) Y.smallEtaleTopology
      (pullback (T n).2 g).smallEtaleTopology).Additive]
    (EiB : (pullback (T n).2 g).Etale ⥤ (pullback (i₀ ≫ (T n).2) g).Etale)
    (hEiB : EiB = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) iB)
    [EiB.IsContinuous (pullback (T n).2 g).smallEtaleTopology
      (pullback (i₀ ≫ (T n).2) g).smallEtaleTopology]
    (EjB : (pullback f₀ g).Etale ⥤ (pullback (i₀ ≫ (T n).2) g).Etale)
    (hEjB : EjB = MorphismProperty.Over.map (P := @Etale) ⊤ (inferInstance : Etale jB))
    [EjB.IsContinuous (pullback f₀ g).smallEtaleTopology (pullback (i₀ ≫ (T n).2) g).smallEtaleTopology]
    [(EjB.sheafPushforwardContinuous (ModuleCat.{0} Λ) (pullback f₀ g).smallEtaleTopology
      (pullback (i₀ ≫ (T n).2) g).smallEtaleTopology).IsRightAdjoint]
    (Ei : P.Etale ⥤ Z.Etale) (hEi : Ei = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) i)
    [Ei.IsContinuous P.smallEtaleTopology Z.smallEtaleTopology]
    (Ej : Y.Etale ⥤ Z.Etale) (hEj : Ej = MorphismProperty.Over.map (P := @Etale) ⊤ (inferInstance : Etale j))
    [Ej.IsContinuous Y.smallEtaleTopology Z.smallEtaleTopology]
    [(Ej.sheafPushforwardContinuous (ModuleCat.{0} Λ) Y.smallEtaleTopology Z.smallEtaleTopology).IsRightAdjoint]
    (EiP : (pullback (T n).2 p).Etale ⥤ (pullback (i₀ ≫ (T n).2) (i ≫ p)).Etale)
    (hEiP : EiP = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) iP)
    [EiP.IsContinuous (pullback (T n).2 p).smallEtaleTopology
      (pullback (i₀ ≫ (T n).2) (i ≫ p)).smallEtaleTopology]
    (EjP : (pullback f₀ g).Etale ⥤ (pullback (i₀ ≫ (T n).2) (i ≫ p)).Etale)
    (hEjP : EjP = MorphismProperty.Over.map (P := @Etale) ⊤ (inferInstance : Etale jP))
    [EjP.IsContinuous (pullback f₀ g).smallEtaleTopology
      (pullback (i₀ ≫ (T n).2) (i ≫ p)).smallEtaleTopology]
    [(EjP.sheafPushforwardContinuous (ModuleCat.{0} Λ) (pullback f₀ g).smallEtaleTopology
      (pullback (i₀ ≫ (T n).2) (i ≫ p)).smallEtaleTopology).IsRightAdjoint]
    (F : Sheaf (pullback f₀ g).smallEtaleTopology (ModuleCat.{0} Λ)) (r : ℕ)
    (hF : ∀ q : ℕ, q ≠ r → IsZero
      (((EB.sheafPushforwardContinuous (ModuleCat.{0} Λ) Y.smallEtaleTopology
        (pullback (T n).2 g).smallEtaleTopology).rightDerived q).obj
        ((EiB.sheafPushforwardContinuous (ModuleCat.{0} Λ) (pullback (T n).2 g).smallEtaleTopology
          (pullback (i₀ ≫ (T n).2) g).smallEtaleTopology).obj
          ((EjB.sheafPullback (ModuleCat.{0} Λ) (pullback f₀ g).smallEtaleTopology
            (pullback (i₀ ≫ (T n).2) g).smallEtaleTopology).obj F))))
    (k : ℕ) :
    Nonempty
      ((Abelian.Ext ((constantSheaf P.smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ))
        ((Ei.sheafPushforwardContinuous (ModuleCat.{0} Λ) P.smallEtaleTopology Z.smallEtaleTopology).obj
          ((Ej.sheafPullback (ModuleCat.{0} Λ) Y.smallEtaleTopology Z.smallEtaleTopology).obj
            (((EB.sheafPushforwardContinuous (ModuleCat.{0} Λ) Y.smallEtaleTopology
              (pullback (T n).2 g).smallEtaleTopology).rightDerived r).obj
              ((EiB.sheafPushforwardContinuous (ModuleCat.{0} Λ) (pullback (T n).2 g).smallEtaleTopology
                (pullback (i₀ ≫ (T n).2) g).smallEtaleTopology).obj
                ((EjB.sheafPullback (ModuleCat.{0} Λ) (pullback f₀ g).smallEtaleTopology
                  (pullback (i₀ ≫ (T n).2) g).smallEtaleTopology).obj F))))) k : Type) ≃+
      (Abelian.Ext ((constantSheaf (pullback (T n).2 p).smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ))
        ((EiP.sheafPushforwardContinuous (ModuleCat.{0} Λ) (pullback (T n).2 p).smallEtaleTopology
          (pullback (i₀ ≫ (T n).2) (i ≫ p)).smallEtaleTopology).obj
          ((EjP.sheafPullback (ModuleCat.{0} Λ) (pullback f₀ g).smallEtaleTopology
            (pullback (i₀ ≫ (T n).2) (i ≫ p)).smallEtaleTopology).obj F)) (k + r) : Type)) := by
  sorry
