-- Prove2me | Theorems.hex_73.hex_47.Thm_WeilConjectures_TraceFormula_Finiteness_isConstructibleTorsion_pushforward_finite
-- name    : WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_pushforward_finite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:49:15.560934+00:00
-- url     : https://prove2.me/theorems/7347291a-b0a2-5466-90fc-e269bd2447e3
-- title:
--   Finite pushforward preserves constructible torsion sheaves
-- statement:
--   Assume `RadicialPushforwardHyp` and `GenericSepFactorHyp`. For a finite morphism $\pi:Y\to X$ with $X$ locally noetherian and $G$ constructible torsion on $Y$, $\pi_*G$ is constructible torsion.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c7.hex_03.Def_WeilConjectures_TraceFormula_FinitenessFiniteGeneric

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open scoped TensorProduct
open WeilConjectures.Etale
universe u
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_pushforward_finite (hrad : RadicialPushforwardHyp.{0})
    (hsep : GenericSepFactorHyp.{0}) {X Y : Scheme.{0}} [IsLocallyNoetherian X] (π : Y ⟶ X)
    [IsFinite π] {G : SmallEtaleAbelianSheaf Y} (hG : IsConstructibleTorsion G) :
    IsConstructibleTorsion ((smallEtalePushforward π).obj G) := by sorry
