-- Prove2me | Theorems.hex_a4.hex_ba.Thm_UpperTheory_V_Alg_isWRing
-- name    : UpperTheory.V.Alg.isWRing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:26:53.636381+00:00
-- url     : https://prove2.me/theorems/a4ba7def-061e-5830-8519-8d2e5d156de2
-- title:
--   Alg: is WRing
-- statement:
--   The Alg construction uses the is WRing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/IsWRing.lean#L8-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/IsWRing.lean#L8-L56

import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_ea.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_OrbitVanishingLocal
import Definitions.hex_bc.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_WPresGrZeroIsCOOfMemMaximalIdeal
import Definitions.hex_b6.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GrGen
import Definitions.hex_f7.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_IsWRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg

theorem UpperTheory.V.Alg.isWRing :
    ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (R : Type) [CommRing R] [Algebra O R] [IsCO O R] (W : WPres O ℤ R) (h : W.HasOrigin), (∀ s, -2 ≤ W.wt s ∧ W.wt s ≤ 2) → IsWRing W.gr (W.originA h) := by sorry
