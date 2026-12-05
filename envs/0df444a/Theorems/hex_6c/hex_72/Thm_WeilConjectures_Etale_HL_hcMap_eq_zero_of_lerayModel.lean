-- Prove2me | Theorems.hex_6c.hex_72.Thm_WeilConjectures_Etale_HL_hcMap_eq_zero_of_lerayModel
-- name    : WeilConjectures.Etale.HL.hcMap_eq_zero_of_lerayModel
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:39:06.387305+00:00
-- url     : https://prove2.me/theorems/6c72d0e3-56b7-5ee1-875a-224a89950a00
-- title:
--   Comparison: vanishing on the Leray model gives vanishing on compactly supported cohomology
-- statement:
--   For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). For a scheme $Y$ and $r\in\mathbb N$, $H^r(Y,-)=\operatorname{Hom}_{D(Y_{\mathrm{et}})}(\mathbb Z[-r],-)$ on the derived category. Let $K$ be algebraically closed with $\ell\neq 0$ in $K$, $B$ a finitely generated $K$-algebra, an elementary fibration datum over $B$ ($X$, $f:X\to\operatorname{Spec}B$, finite $\pi:X\to\mathbb P^1_B$) with an open immersion $e:W\to X$, and a proper $\bar S$ over $K$ with a closed immersion $i_S:Z_S\to\bar S$ and an isomorphism $e_S:\operatorname{Spec}B\cong\bar S\setminus Z_S$; write $\bar\jmath_S:\operatorname{Spec}B\to\bar S$ for the resulting open immersion. The Leray model is $E=\bar\jmath_{S!}\circ Rf_!:\mathrm{Ab}(W_{\mathrm{et}})\to D(\bar S_{\mathrm{et}})$, with $Rf_!=Rf_*e_!$ on $D^+$.
--
--   With the data of the Leray model and $E=\bar\jmath_{S!}\circ Rf_!$ (applied to sheaves in degree $0$): for every étale $m:W'\to W$ and $\nu,r$, if $H^r(\bar S,E(\Lambda_m\to\Lambda_W))=0$, then $H^r(\bar X,\bar\jmath_!\Lambda_{hjm})\to H^r(\bar X,\bar\jmath_!\Lambda_{hj})$ is zero.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, induction through the Leray spectral sequence $H^p(S,R^qf_!)\Rightarrow H^{p+q}_c$, p. 148 (PDF p. 164). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_55.hex_09.Def_WeilConjectures_HcMapEqZeroOfLerayModelDefs

attribute [local instance] hlCShriekExact

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.P1Proper.ElemFib
open WeilConjectures.PoincareDuality.FundSucc (hcLerayH)
open WeilConjectures.TraceFormula.Additivity (mapPlus)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.HL.hcMap_eq_zero_of_lerayModel (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ)
    {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
    (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g] (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective K g)
    [SmoothOfRelativeDimension (d + 1) (jCompl i ≫ g)]
    (V : Scheme.{0}) (j : V ⟶ (openCompl i).toScheme) [Etale j]
    (W : Scheme.{0}) (h : W ⟶ V) [IsOpenImmersion h] (B : Type) [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (D : ElemFibData B) (e : W ⟶ D.X) [IsOpenImmersion e]
    (q : Spec (.of B) ⟶ Spec (.of K)) [IsAffine W]
    (hfac : e ≫ D.f ≫ q = h ≫ j ≫ jCompl i ≫ g)
    {Sb Zs : Scheme.{0}} (gS : Sb ⟶ Spec (.of K)) (iS : Zs ⟶ Sb) [IsClosedImmersion iS]
    [IsProper gS] (hprojS : WeilConjectures.TraceFormula.Additivity.LocallyProjective K gS)
    (eS : Spec (.of B) ⟶ (openCompl iS).toScheme) [IsIso eS] (heS : eS ≫ jCompl iS ≫ gS = q) :
    let E : SmallEtaleAbelianSheaf W ⥤ DerivedCategory (SmallEtaleAbelianSheaf Sb) :=
      DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf W) 0 ⋙
        FundSucc.LC.lerayShriekAb e D.f ⋙ mapPlus (shriek (eS ≫ jCompl iS)) ⋙
          DerivedCategory.Plus.ι
    ∀ {W' : Scheme.{0}} (m : W' ⟶ W) [Etale m] (ν r : ℕ),
      (hcLerayH Sb r).map (E.map (shriekGenMap ℓ (𝟙 W) m ν)) = 0 →
        hcMap i (shriekGenMap ℓ (h ≫ j) m ν) r = 0 := by sorry
