-- Prove2me | Theorems.hex_bb.hex_aa.Thm_WeilConjectures_HigherDirectImage_Curve_exists_res_gT_ne_zero
-- name    : WeilConjectures.HigherDirectImage.Curve.exists_res_gT_ne_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T19:17:27.681189+00:00
-- url     : https://prove2.me/theorems/bbaa91f8-0a45-5c04-80c9-30683c476410
-- title:
--   A degree-two class nonzero on the geometric fibre
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. For $\ell$ prime invertible on $A$ and data `R2Data D α`, there is $x\in H^2(X_{O,\bar s},\mathbb Z/\ell)$ whose restriction along $g_T$ is nonzero.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 69.1 (tag 03RQ), p. 111. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 28.1 (tag 03PL), Kummer sequence, p. 31. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3b.hex_ee.Def_WeilConjectures_HigherDirectImage_CurveR2

open WeilConjectures WeilConjectures.HigherDirectImage
open WeilConjectures.HigherDirectImage.Curve
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.HigherDirectImage.Res WeilConjectures.HigherDirectImage.Closed WeilConjectures.Etale.GabberAffine
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)
variable [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]
variable {D α}

theorem WeilConjectures.HigherDirectImage.Curve.exists_res_gT_ne_zero (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : A)) (d : R2Data D α) :
    ∃ x : Ext (freeSheaf (smallEtaleSiteTopology (XO D s)) (topEtale _))
      ((smallEtalePullback (pO D s)).obj (const D.X (TorsionColim.zmodAb.{0} ℓ))) 2,
      res (gT D α) _ 2 x ≠ 0 := by sorry
