-- Prove2me | Theorems.hex_68.hex_fb.Thm_PI_LocHerm_Glue_mem_of_proj_eq_zero
-- name    : PI.LocHerm.Glue.mem_of_proj_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:57:47.852611+00:00
-- url     : https://prove2.me/theorems/68fb03f8-f1e2-5e3b-9b3a-7d23b778c378
-- title:
--   Glue: mem of proj eq zero
-- statement:
--   The Glue construction uses the mem of proj eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalGluing/MemOfProjEqZero.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalGluing/MemOfProjEqZero.lean#L42-L44

import Definitions.hex_a1.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_LocGlueOfPair
import Definitions.hex_22.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_MemOfProjEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism.MainNotions.S.Loc
open PI PI.LocHerm PI.LocHerm.Glue
variable {E : Type} [CommRing E] {V : Type} [AddCommGroup V] [Module E V]

theorem PI.LocHerm.Glue.mem_of_proj_eq_zero {A B : Submodule E V} (hAB : IsCompl A B) {x : V}
    (h : (A.projectionOnto B hAB x : V) = 0) : x ∈ B := by sorry
