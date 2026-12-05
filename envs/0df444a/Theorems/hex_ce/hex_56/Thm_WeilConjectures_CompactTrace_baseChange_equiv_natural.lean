-- Prove2me | Theorems.hex_ce.hex_56.Thm_WeilConjectures_CompactTrace_baseChange_equiv_natural
-- name    : WeilConjectures.CompactTrace.baseChange_equiv_natural
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:38:01.475138+00:00
-- url     : https://prove2.me/theorems/ce56fcd4-3f82-574c-b56c-68ad7bf45ca6
-- title:
--   Characterized fibre isomorphisms are natural in the coefficient
-- statement:
--   Let $f:P\to S$ and $s:\operatorname{Spec}\Omega\to S$ a geometric point, with geometric fibre $P_s=P\times_S\operatorname{Spec}\Omega$. An isomorphism $e:(R^qf_*F)_s\cong H^q(P_s,G)$ is said to be characterized (for $\iota:F|_{P_s}\cong G$) when the germ of $\iota^{-1}(e(y))$ is the image of $y$ under the base change map, for all $y$. Let $\varphi:F_1\to F_2$ and $\varphi_s:G_1\to G_2$ be compatible with $\iota_1$, $\iota_2$, and $e_1$, $e_2$ characterized isomorphisms in degree $q$. Then $e_2\circ(R^qf_*\varphi)_s=H^q(\varphi_s)\circ e_1$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a1.hex_23.Def_WeilConjectures_CompactTrace_CompactTraceGeometricFiberComparison

set_option autoImplicit false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CompactTrace.baseChange_equiv_natural {P S : Scheme.{0}} (f : P ⟶ S)
    {Omega : Type} [Field Omega] [IsSepClosed Omega] (s : Spec (.of Omega) ⟶ S) (q : ℕ)
    {F₁ F₂ : SmallEtaleAbelianSheaf P} (φ : F₁ ⟶ F₂)
    {G₁ G₂ : SmallEtaleAbelianSheaf (pullback f s)}
    (ι₁ : (smallEtalePullback (pullback.fst f s)).obj F₁ ≅ G₁)
    (ι₂ : (smallEtalePullback (pullback.fst f s)).obj F₂ ≅ G₂) (φs : G₁ ⟶ G₂)
    (hsq : (smallEtalePullback (pullback.fst f s)).map φ ≫ ι₂.hom = ι₁.hom ≫ φs)
    (e₁ : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage f q).obj F₁)) ≃+
      SmallEtaleCohomology (pullback f s) G₁ q)
    (e₂ : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage f q).obj F₂)) ≃+
      SmallEtaleCohomology (pullback f s) G₂ q)
    (h₁ : ∀ y, WeilConjectures.CompactTrace.cohomologyToStalk (pullback.snd f s) q _
      (Sheaf.H.map ι₁.inv q (e₁ y)) = WeilConjectures.CompactTrace.stalkBaseChange f s q F₁ y)
    (h₂ : ∀ y, WeilConjectures.CompactTrace.cohomologyToStalk (pullback.snd f s) q _
      (Sheaf.H.map ι₂.inv q (e₂ y)) = WeilConjectures.CompactTrace.stalkBaseChange f s q F₂ y) :
    ∀ y, e₂ (((Scheme.pointSmallEtale s).sheafFiber.map ((higherDirectImage f q).map φ)).hom y) =
      Sheaf.H.map φs q (e₁ y) := by sorry
