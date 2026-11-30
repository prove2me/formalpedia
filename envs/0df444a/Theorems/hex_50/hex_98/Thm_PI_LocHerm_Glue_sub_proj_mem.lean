-- Prove2me | Theorems.hex_50.hex_98.Thm_PI_LocHerm_Glue_sub_proj_mem
-- name    : PI.LocHerm.Glue.sub_proj_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:55:45.984842+00:00
-- url     : https://prove2.me/theorems/50989db9-bf28-4f16-99d7-e7a637aa9a1f
-- title:
--   Glue: sub proj mem
-- statement:
--   The Glue construction uses the sub proj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalGluing/MemOfProjEqZero.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalGluing/MemOfProjEqZero.lean#L37-L40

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

theorem PI.LocHerm.Glue.sub_proj_mem {A B : Submodule E V} (hAB : IsCompl A B) (x : V) :
    x - (A.projectionOnto B hAB x : V) ∈ B := by sorry
