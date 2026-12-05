-- Prove2me | Theorems.hex_b6.hex_79.Thm_WeilConjectures_Etale_isIso_iff_closed_fiber_geometric_stalks
-- name    : WeilConjectures.Etale.isIso_iff_closed_fiber_geometric_stalks
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:27.55676+00:00
-- url     : https://prove2.me/theorems/b67939eb-f142-5066-92e3-e3d9f010fc5b
-- title:
--   Isomorphisms of abelian sheaves can be tested at geometric points closed in their fibres
-- statement:
--   Let $f:T\to S$ be locally of finite type. A morphism $\varphi$ of abelian sheaves on $T_{\mathrm{et}}$ is an isomorphism if and only if it induces isomorphisms on stalks at every geometric point whose image is closed in its fibre over $S$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Remark 2.12 and its sharpening, p. 27 (PDF p. 43). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
universe u

theorem WeilConjectures.Etale.isIso_iff_closed_fiber_geometric_stalks
    {T S : Scheme.{u}} (f : T ⟶ S) [hf : LocallyOfFiniteType f]
    {F G : SmallEtaleAbelianSheaf T} (φ : F ⟶ G) :
    IsIso φ ↔ ∀ (Ω : Type u) [hΩ : Field Ω] [hsep : IsSepClosed Ω]
      (s : Spec (.of Ω) ⟶ T),
      IsClosed ({f.asFiber (s default)} : Set (f.fiber (f (s default)))) →
        IsIso (((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{u + 1})).map φ) := by sorry
