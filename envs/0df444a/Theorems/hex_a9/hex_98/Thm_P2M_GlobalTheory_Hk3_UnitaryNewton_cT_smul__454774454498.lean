-- Prove2me | Theorems.hex_a9.hex_98.Thm_P2M_GlobalTheory_Hk3_UnitaryNewton_cT_smul__454774454498
-- name    : P2M_GlobalTheory_Hk3_UnitaryNewton_cT_smul__454774454498
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:38.454562+00:00
-- url     : https://prove2.me/theorems/a99802a6-e72e-594c-9726-027423a03f35
-- title:
--   P2 M Global Theory Hk3 Unitary Newton c T smul  454774454498: P2 M Global Theory Hk3 Unitary Newton c T smul  454774454498
-- statement:
--   The P2 M Global Theory Hk3 Unitary Newton c T smul  454774454498 construction uses the P2 M Global Theory Hk3 Unitary Newton c T smul  454774454498 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryGroupNewtonLiftStep.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryGroupNewtonLiftStep.lean#L16-L17

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
import Definitions.hex_0a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqZeroOfForallDvdPow
import Definitions.hex_c5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSelfEqOneIffOfLinearOrderedCommGroupWithZero
import Definitions.hex_21.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryGroupNewtonLiftStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.UnitaryNewton
open Formalism.UG GlobalTheory.Hk3.IntWitt GlobalTheory.Hk3.IntWittBase
variable {L : Type} [Field L]

theorem P2M_GlobalTheory_Hk3_UnitaryNewton_cT_smul__454774454498 (σ : L →+* L) {n : ℕ} (s : L) (A : Matrix (Fin n) (Fin n) L) :
    cT σ (s • A) = σ s • cT σ A := by sorry

alias «GlobalTheory».«Hk3».«UnitaryNewton».«cT_smul'» := P2M_GlobalTheory_Hk3_UnitaryNewton_cT_smul__454774454498
