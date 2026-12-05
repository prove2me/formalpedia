-- Prove2me | Theorems.hex_80.hex_5c.Thm_WeilConjectures_Etale_openCounitConst_pullback_self
-- name    : WeilConjectures.Etale.openCounitConst_pullback_self
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:09:19.530818+00:00
-- url     : https://prove2.me/theorems/805c6e3e-db98-5b57-b995-0d2746dd6ce2
-- title:
--   The counit of an open immersion pulled back along itself, on constant sheaves
-- statement:
--   For an open immersion $\sigma':W\to X$ and an abelian group $\Lambda$, $\sigma'^*$ of the counit $\sigma'_!\Lambda_W\to\Lambda_X$ followed by $\sigma'^*\Lambda_X\cong\Lambda_W$ equals the cartesian identification of the square $(\mathrm{id},\mathrm{id},\sigma',\sigma')$ followed by $\mathrm{id}_!\cong\mathrm{id}$ and the constant comparison.
-- source:
--   Auxiliary step, of this formalization, in the proof of “Restriction of the trace of affine space to an open section”, which follows SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Theorem 6.2.3 (Var 2, Var 3), p. 263; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 e), (2.9.2)–(2.9.3) and proof, p. 361. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5b.hex_38.Def_WeilConjectures_Etale_OpenCounitConst

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
local notation "PB" => smallEtalePullback
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.openCounitConst_pullback_self {W X : Scheme.{0}} (σ' : W ⟶ X) [IsOpenImmersion σ']
    (hj : IsPullback (𝟙 W) (𝟙 W) σ' σ') (Λ : Ab.{1}) :
    (PB σ').map ((openCounitConst σ').app Λ) ≫ (constIso σ' Λ).hom =
      (shriekCartesianIso σ' σ' (𝟙 W) (𝟙 W) hj).hom.app (const W Λ) ≫
        (shriekIdIso W).hom.app ((PB (𝟙 W)).obj (const W Λ)) ≫ (constIso (𝟙 W) Λ).hom := by sorry
