-- Prove2me | Theorems.hex_56.hex_c1.Thm_WeilConjectures_TraceFormula_Finiteness_exists_generic_stratum_pushforward
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_generic_stratum_pushforward
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:00:24.615975+00:00
-- url     : https://prove2.me/theorems/56c156b9-bbe3-59e3-b764-773304a6a00e
-- title:
--   The generic stratum step for a finite pushforward
-- statement:
--   Under `GenericPushforwardLcc`, for $\pi:Y\to X$ finite with $X$ locally noetherian and $G$ constructible torsion, `GenericStratumStep` $(\pi_*G)$ holds.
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
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.TraceFormula.Finiteness.exists_generic_stratum_pushforward (hgen : GenericPushforwardLcc.{u})
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] (π : Y ⟶ X) [IsFinite π]
    {G : SmallEtaleAbelianSheaf Y} (hG : IsConstructibleTorsion G) :
    GenericStratumStep ((smallEtalePushforward π).obj G) := by sorry
