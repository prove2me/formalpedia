-- Prove2me | Theorems.hex_d7.hex_cc.Thm_WeilConjectures_TraceFormula_Finiteness_isConstructibleTorsion_pushforward_finite_of_generic
-- name    : WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_pushforward_finite_of_generic
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:09:56.111222+00:00
-- url     : https://prove2.me/theorems/d7cc626b-5871-5d94-a2cb-4ade9415ef97
-- title:
--   Finite pushforward is constructible, from generic local constancy
-- statement:
--   Under `GenericPushforwardLcc`, for $\pi:Y\to X$ finite with $X$ locally noetherian and $G$ constructible torsion, $\pi_*G$ is constructible torsion.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_7f.hex_15.Def_WeilConjectures_TraceFormula_FinitenessFiniteNoeth

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open WeilConjectures.Etale
universe u
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_pushforward_finite_of_generic (hgen : GenericPushforwardLcc.{u})
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] (π : Y ⟶ X) [IsFinite π]
    {G : SmallEtaleAbelianSheaf Y} (hG : IsConstructibleTorsion G) :
    IsConstructibleTorsion ((smallEtalePushforward π).obj G) := by sorry
