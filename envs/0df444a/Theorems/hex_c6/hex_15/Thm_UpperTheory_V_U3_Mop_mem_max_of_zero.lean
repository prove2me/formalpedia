-- Prove2me | Theorems.hex_c6.hex_15.Thm_UpperTheory_V_U3_Mop_mem_max_of_zero
-- name    : UpperTheory.V.U3.Mop.mem_max_of_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:37:50.638483+00:00
-- url     : https://prove2.me/theorems/c615a79d-e0e5-56b2-8a72-ce3fb3fe5aaa
-- title:
--   Mop: mem max of zero
-- statement:
--   The Mop construction uses the mem max of zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/MopBase.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/MopBase.lean#L62-L65

import Definitions.hex_af.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_IsLocPres
import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueFixedPointOfAdicContraction
import Definitions.hex_74.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MopBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.U3 UpperTheory.V.U3.Mop

theorem UpperTheory.V.U3.Mop.mem_max_of_zero {O R : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] [CommRing R] [Algebra O R] [IsCO O R] (x : R →ₐ[O] O) {z : R} (hz : x z = 0) :
    z ∈ maximalIdeal R := by sorry
