-- Prove2me | Theorems.hex_6f.hex_26.Thm_P2M_PIW_MassDataColumns_dlH_dlH__c37c596920ba
-- name    : P2M_PIW_MassDataColumns_dlH_dlH__c37c596920ba
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:46:00.518214+00:00
-- url     : https://prove2.me/theorems/6f266e8e-635f-5aac-be8f-ba8ba0f79e5b
-- title:
--   P2 M PIW Mass Data Columns dl H dl H  c37c596920ba: P2 M PIW Mass Data Columns dl H dl H  c37c596920ba
-- statement:
--   The P2 M PIW Mass Data Columns dl H dl H  c37c596920ba construction uses the P2 M PIW Mass Data Columns dl H dl H  c37c596920ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/OneSubMulOneAdd.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/OneSubMulOneAdd.lean#L12-L13

import Definitions.hex_0e.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdaptGen
import Definitions.hex_aa.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_OneSubMulOneAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Matrix Formalism.FourierDecayAlt.S3
open scoped Matrix
variable {K : Type} [Field K] (O : Subring K) {r k : ℕ}

theorem P2M_PIW_MassDataColumns_dlH_dlH__c37c596920ba (s : Idx r k) : dlH (dlH s) = s := by sorry

alias «PIW».«MassDataColumns».«dlH_dlH'» := P2M_PIW_MassDataColumns_dlH_dlH__c37c596920ba
