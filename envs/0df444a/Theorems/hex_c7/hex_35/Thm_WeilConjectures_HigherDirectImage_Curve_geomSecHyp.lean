-- Prove2me | Theorems.hex_c7.hex_35.Thm_WeilConjectures_HigherDirectImage_Curve_geomSecHyp
-- name    : WeilConjectures.HigherDirectImage.Curve.geomSecHyp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T19:17:26.328302+00:00
-- url     : https://prove2.me/theorems/c735f87f-2e8c-5f6c-82fa-e77b6d4d6a86
-- title:
--   The geometric section hypothesis holds for relative curves
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. `GeomSecHyp D α` holds: every finite étale cover of $X_{O,\bar s}$ with a section over $\bar X_{0,\bar t}$ has a section over $\bar X_{0,\bar s}$.
-- source:
--   Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 11.2 (tag 0BQL) and Proposition 11.3 (tag 0BQM), p. 27. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 50.2 (tag 00IA), p. 117. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_80.hex_a0.Def_WeilConjectures_HigherDirectImage_CurveR1

open WeilConjectures WeilConjectures.HigherDirectImage
open WeilConjectures.HigherDirectImage.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.HigherDirectImage.Res WeilConjectures.HigherDirectImage.Closed
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)
variable {D α}

theorem WeilConjectures.HigherDirectImage.Curve.geomSecHyp [SmoothOfRelativeDimension 1 D.f] : GeomSecHyp D α := by sorry
