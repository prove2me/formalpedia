-- Prove2me | Theorems.hex_ba.hex_46.Thm_WeilConjectures_Etale_pullbackCoeff_bdry
-- name    : WeilConjectures.Etale.pullbackCoeff_bdry
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:18.279924+00:00
-- url     : https://prove2.me/theorems/ba46280d-2d28-5a9f-8911-1e69d625adab
-- title:
--   Pullback of cohomology along a morphism of short exact sequences commutes with connecting maps
-- statement:
--   Let $g:Y'\to Y$ (universe $u$), $0\to S_1\to S_2\to S_3\to0$ short exact on $Y_{ét}$, $0\to S'_1\to S'_2\to S'_3\to0$ short exact on $Y'_{ét}$, and $\beta_k:S_k\to g_*S'_k$ compatible maps. For every $i$ and $e\in H^i(Y,S_3)$, the pullback along $(g,\beta_1)$ of $\partial e\in H^{i+1}(Y,S_1)$ equals $\partial$ of the pullback of $e$ along $(g,\beta_3)$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff

open WeilConjectures
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
variable {S : ShortComplex (SmallEtaleAbelianSheaf Y)} {S' : ShortComplex (SmallEtaleAbelianSheaf Y')}
  (hS : S.ShortExact) (hS' : S'.ShortExact)
  (β₁ : S.X₁ ⟶ (smallEtalePushforward g).obj S'.X₁) (β₂ : S.X₂ ⟶ (smallEtalePushforward g).obj S'.X₂)
  (β₃ : S.X₃ ⟶ (smallEtalePushforward g).obj S'.X₃)
  (h₁₂ : S.f ≫ β₂ = β₁ ≫ (smallEtalePushforward g).map S'.f)
  (h₂₃ : S.g ≫ β₃ = β₂ ≫ (smallEtalePushforward g).map S'.g)
include h₁₂ h₂₃

theorem WeilConjectures.Etale.pullbackCoeff_bdry (i : ℕ) (e : S.X₃.H i) :
    pullbackCoeff g β₁ (i + 1) (bdry hS i e) = bdry hS' i (pullbackCoeff g β₃ i e) := by sorry
