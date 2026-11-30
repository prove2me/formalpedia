-- Prove2me | Theorems.hex_7c.hex_6c.Thm_GlobalTheory_RegSS_unitaryCommutant
-- name    : GlobalTheory.RegSS.unitaryCommutant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T07:04:36.470054+00:00
-- url     : https://prove2.me/theorems/7c6c0e69-dfcf-5fbb-ae5e-ed2cea4cdb68
-- title:
--   Reg SS: unitary Commutant
-- statement:
--   The Reg SS construction uses the unitary Commutant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryGroupCommutantScalars.lean#L174-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryGroupCommutantScalars.lean#L174-L203

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupCommutantScalars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open GlobalTheory GlobalTheory.RegSS
open UComm

theorem GlobalTheory.RegSS.unitaryCommutant : UnitaryCommutant := by sorry
