-- Prove2me | Theorems.hex_d7.hex_d2.Thm_GlobalTheory_AlgClosedResidueField_isAlgClosed_residueField
-- name    : GlobalTheory.AlgClosedResidueField.isAlgClosed_residueField
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T17:08:22.377745+00:00
-- url     : https://prove2.me/theorems/d7d29022-9ecb-4357-a2df-dce84420ac65
-- title:
--   Alg Closed Residue Field: is Alg Closed residue Field
-- statement:
--   The Alg Closed Residue Field construction uses the is Alg Closed residue Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsAlgClosedResidueField.lean#L7-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsAlgClosedResidueField.lean#L7-L26

import Mathlib
import Definitions.hex_1b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgClosedResidueField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.AlgClosedResidueField

theorem GlobalTheory.AlgClosedResidueField.isAlgClosed_residueField {K : Type} [Field K] (O : ValuationSubring K) [IsAlgClosed K] :
    IsAlgClosed (IsLocalRing.ResidueField O) := by sorry
