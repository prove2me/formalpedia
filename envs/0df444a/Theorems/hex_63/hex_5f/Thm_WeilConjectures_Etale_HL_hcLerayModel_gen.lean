-- Prove2me | Theorems.hex_63.hex_5f.Thm_WeilConjectures_Etale_HL_hcLerayModel_gen
-- name    : WeilConjectures.Etale.HL.hcLerayModel_gen
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:20:08.179492+00:00
-- url     : https://prove2.me/theorems/635f22a9-fac0-56ea-939a-ce908b51f433
-- title:
--   A Leray model for compactly supported cohomology of generators
-- statement:
--   For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). For a scheme $Y$ and $r\in\mathbb N$, $H^r(Y,-)=\operatorname{Hom}_{D(Y_{\mathrm{et}})}(\mathbb Z[-r],-)$ on the derived category. Let $K$ be algebraically closed with $\ell\neq 0$ in $K$, $B$ a finitely generated $K$-algebra, an elementary fibration datum over $B$ ($X$, $f:X\to\operatorname{Spec}B$, finite $\pi:X\to\mathbb P^1_B$) with an open immersion $e:W\to X$, and a proper $\bar S$ over $K$ with a closed immersion $i_S:Z_S\to\bar S$ and an isomorphism $e_S:\operatorname{Spec}B\cong\bar S\setminus Z_S$; write $\bar\jmath_S:\operatorname{Spec}B\to\bar S$ for the resulting open immersion. The Leray model is $E=\bar\jmath_{S!}\circ Rf_!:\mathrm{Ab}(W_{\mathrm{et}})\to D(\bar S_{\mathrm{et}})$, with $Rf_!=Rf_*e_!$ on $D^+$.
--
--   Let moreover $g:\bar X\to\operatorname{Spec}K$ be proper and locally projective, $i:Z\to\bar X$ a closed immersion with complement smooth of relative dimension $d+1$, $j:V\to\bar X\setminus Z$ étale, $h:W\to V$ an open immersion with $W$ affine and $e\circ f$ followed by $\operatorname{Spec}B\to\operatorname{Spec}K$ equal to $g\circ\bar\jmath\circ j\circ h$, and $\bar S$ locally projective. There is a functor $E:\mathrm{Ab}(W_{\mathrm{et}})\to D(\bar S_{\mathrm{et}})$ such that: (comparison) for every étale $m:W'\to W$, if $H^r(\bar S,E(\Lambda_m\to\Lambda_W))=0$ then $H^r(\bar X,\bar\jmath_!\Lambda_{hjm})\to H^r(\bar X,\bar\jmath_!\Lambda_{hj})$ is zero; and (steps) for $\psi:F\to G$ between sheaves killed by a power of $\ell$, the vanishing of $H^p(\bar S,\bar\jmath_{S!}R^kf_!\psi)$ for $p+k=r$ implies the vanishing on $H^r$ of the corresponding truncation of $E(\psi)$, for $k=2,1,0$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, induction through the Leray spectral sequence $H^p(S,R^qf_!)\Rightarrow H^{p+q}_c$, p. 148 (PDF p. 164). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_35.hex_60.Def_WeilConjectures_PoincareDuality_FundSuccHcLeray

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.P1Proper.ElemFib
open WeilConjectures.PoincareDuality.FundSucc (hcLerayH)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.HL.hcLerayModel_gen (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K)) (i : Zc ⟶ Xb)
    [IsClosedImmersion i] [IsProper g] (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective K g)
    [SmoothOfRelativeDimension (d + 1) (jCompl i ≫ g)]
    (V : Scheme.{0}) (j : V ⟶ (openCompl i).toScheme) [Etale j]
    (W : Scheme.{0}) (h : W ⟶ V) [IsOpenImmersion h] (B : Type) [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (D : ElemFibData B) (e : W ⟶ D.X) [IsOpenImmersion e]
    (q : Spec (.of B) ⟶ Spec (.of K)) [IsAffine W]
    (hfac : e ≫ D.f ≫ q = h ≫ j ≫ jCompl i ≫ g)
    {Sb Zs : Scheme.{0}} (gS : Sb ⟶ Spec (.of K)) (iS : Zs ⟶ Sb) [IsClosedImmersion iS]
    [IsProper gS] (hprojS : WeilConjectures.TraceFormula.Additivity.LocallyProjective K gS)
    (eS : Spec (.of B) ⟶ (openCompl iS).toScheme) [IsIso eS] (heS : eS ≫ jCompl iS ≫ gS = q) :
    ∃ E : SmallEtaleAbelianSheaf W ⥤ DerivedCategory (SmallEtaleAbelianSheaf Sb),
      (∀ {W' : Scheme.{0}} (m : W' ⟶ W) [Etale m] (ν r : ℕ),
        (hcLerayH Sb r).map (E.map (shriekGenMap ℓ (𝟙 W) m ν)) = 0 →
          hcMap i (shriekGenMap ℓ (h ≫ j) m ν) r = 0) ∧
      (∀ {F G : SmallEtaleAbelianSheaf W} (ψ : F ⟶ G), (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) →
        (∃ N : ℕ, (ℓ ^ N) • 𝟙 G = 0) → ∀ r : ℕ,
          (∀ p, p + 2 = r → hcMap iS ((shriek eS).map ((RfShriek.higher e D.f 2).map ψ)) p = 0) →
            (hcLerayH Sb r).map ((DerivedCategory.TStructure.t.truncGT 1).map
              ((DerivedCategory.TStructure.t.truncGT 0).map (E.map ψ))) = 0) ∧
      (∀ {F G : SmallEtaleAbelianSheaf W} (ψ : F ⟶ G), (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) →
        (∃ N : ℕ, (ℓ ^ N) • 𝟙 G = 0) → ∀ r : ℕ,
          (∀ p, p + 1 = r → hcMap iS ((shriek eS).map ((RfShriek.higher e D.f 1).map ψ)) p = 0) →
            (hcLerayH Sb r).map ((DerivedCategory.TStructure.t.truncLE 1).map
              ((DerivedCategory.TStructure.t.truncGT 0).map (E.map ψ))) = 0) ∧
      (∀ {F G : SmallEtaleAbelianSheaf W} (ψ : F ⟶ G), (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) →
        (∃ N : ℕ, (ℓ ^ N) • 𝟙 G = 0) → ∀ r : ℕ,
          (∀ p, p + 0 = r → hcMap iS ((shriek eS).map ((RfShriek.higher e D.f 0).map ψ)) p = 0) →
            (hcLerayH Sb r).map ((DerivedCategory.TStructure.t.truncLE 0).map (E.map ψ)) = 0) := by sorry
