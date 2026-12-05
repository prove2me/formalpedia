-- Prove2me | Theorems.hex_a4.hex_47.Thm_WeilConjectures_Etale_TorsionKilling_mono_unit_of_lift
-- name    : WeilConjectures.Etale.TorsionKilling.mono_unit_of_lift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:45:30.730892+00:00
-- url     : https://prove2.me/theorems/a4477c35-9a7a-532d-ae25-8f2e29727eb4
-- title:
--   The unit of a surjective-on-points morphism is a monomorphism
-- statement:
--   Let $\rho:Y'\to Y$ be a morphism of schemes (universe $u$) such that every geometric point $\operatorname{Spec}\Omega\to Y$, $\Omega$ algebraically closed, lifts to $Y'$. For every abelian sheaf $G$ on $Y_{ét}$, the unit $G\to\rho_*\rho^{*}G$ is a monomorphism.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {Y Y' : Scheme.{u}} (ρ : Y' ⟶ Y)

theorem WeilConjectures.Etale.TorsionKilling.mono_unit_of_lift
    (hρ : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Y),
      ∃ t : Spec (.of Ω) ⟶ Y', t ≫ ρ = s)
    (G : SmallEtaleAbelianSheaf Y) :
    Mono ((smallEtalePullbackPushforwardAdjunction ρ).unit.app G) := by sorry
