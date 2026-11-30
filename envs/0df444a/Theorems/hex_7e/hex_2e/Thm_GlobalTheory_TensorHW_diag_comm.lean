-- Prove2me | Theorems.hex_7e.hex_2e.Thm_GlobalTheory_TensorHW_diag_comm
-- name    : GlobalTheory.TensorHW.diag_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:54:23.854712+00:00
-- url     : https://prove2.me/theorems/7e2e99c0-c335-4f85-a7c0-8a56f0417c25
-- title:
--   Tensor HW: diag comm
-- statement:
--   The Tensor HW construction uses the diag comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightTensor.lean#L73-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightTensor.lean#L73-L81

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory GlobalTheory.TensorHW
variable {p q : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.TensorHW.diag_comm (c : Ix p q → ℂ) (a b : Ix p q) :
    (Matrix.diagonal c : Mat p q) * Eab a b - Eab a b * Matrix.diagonal c = (c a - c b) • Eab a b := by sorry
