-- Prove2me | Theorems.hex_9a.hex_66.Thm_P2M_PI_UnitaryGroupMassFormula_CntFormula_mem_smulLat_iff__e05de88259fa
-- name    : P2M_PI_UnitaryGroupMassFormula_CntFormula_mem_smulLat_iff__e05de88259fa
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:37:58.028481+00:00
-- url     : https://prove2.me/theorems/9a666363-eb38-55c5-840d-49f523ef9035
-- title:
--   P2 M PI Unitary Group Mass Formula Cnt Formula mem smul Lat iff  e05de88259fa: P2 M PI Unitary Group Mass Formula Cnt Formula mem smul Lat iff  e05de88259fa
-- statement:
--   The P2 M PI Unitary Group Mass Formula Cnt Formula mem smul Lat iff  e05de88259fa construction uses the P2 M PI Unitary Group Mass Formula Cnt Formula mem smul Lat iff  e05de88259fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/MemSmulLatCoord.lean#L30-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/MemSmulLatCoord.lean#L30-L52

import Mathlib
import Definitions.hex_72.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGS
import Definitions.hex_ae.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGSDvr
import Definitions.hex_e4.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_MemSmulLatCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S
open Classical ValuativeRel
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E}
  {V : Type} [AddCommGroup V] [Module E V]

theorem P2M_PI_UnitaryGroupMassFormula_CntFormula_mem_smulLat_iff__e05de88259fa (H : Loc.HermSp M V) (Λ : Submodule M.L.O V) (c : E) (x : V) :
    x ∈ H.smulLat c Λ ↔ ∃ y ∈ Λ, x = c • y := by sorry

alias «PI».«UnitaryGroupMassFormula».«CntFormula».«mem_smulLat_iff'» := P2M_PI_UnitaryGroupMassFormula_CntFormula_mem_smulLat_iff__e05de88259fa
