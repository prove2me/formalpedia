-- Prove2me | Theorems.hex_86.hex_7b.Thm_UpperTheory_V_Alg_wPres_gr_zero_isCO_of_mem_maximalIdeal
-- name    : UpperTheory.V.Alg.wPres_gr_zero_isCO_of_mem_maximalIdeal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:11:40.533796+00:00
-- url     : https://prove2.me/theorems/867bf9b9-f9f4-52ea-81a5-a6d653cf3951
-- title:
--   Alg: w Pres gr zero is CO of mem maximal Ideal
-- statement:
--   The Alg construction uses the w Pres gr zero is CO of mem maximal Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/WPresGrZeroIsCOOfMemMaximalIdeal.lean#L71-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/WPresGrZeroIsCOOfMemMaximalIdeal.lean#L71-L107

import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_39.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Gordan
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_bc.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_WPresGrZeroIsCOOfMemMaximalIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg

theorem UpperTheory.V.Alg.wPres_gr_zero_isCO_of_mem_maximalIdeal :
    ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [DecidableEq X] (R : Type) [CommRing R] [Algebra O R] [IsCO O R] (W : WPres O X R), (∀ s, W.z s ∈ maximalIdeal R) → IsCO O (W.gr 0) := by sorry
