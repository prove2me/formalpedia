-- Prove2me | Theorems.hex_da.hex_ba.Thm_P2M_GlobalTheory_Hk3_VacPhase_cT_mul__7eb158d1c4b2
-- name    : P2M_GlobalTheory_Hk3_VacPhase_cT_mul__7eb158d1c4b2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:55:57.576601+00:00
-- url     : https://prove2.me/theorems/daba9888-39c5-533c-907c-e796d6aa5206
-- title:
--   P2 M Global Theory Hk3 Vac Phase c T mul  7eb158d1c4b2: P2 M Global Theory Hk3 Vac Phase c T mul  7eb158d1c4b2
-- statement:
--   The P2 M Global Theory Hk3 Vac Phase c T mul  7eb158d1c4b2 construction uses the P2 M Global Theory Hk3 Vac Phase c T mul  7eb158d1c4b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/VacuumPhaseSubTraceMemIntegers.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/VacuumPhaseSubTraceMemIntegers.lean#L13-L15

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Gam0
import Definitions.hex_f9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_VacuumPhaseSubTraceMemIntegers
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
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.VacPhase
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem P2M_GlobalTheory_Hk3_VacPhase_cT_mul__7eb158d1c4b2 (σ : L →+* L) {a b c : ℕ} (A : Matrix (Fin a) (Fin b) L) (B : Matrix (Fin b) (Fin c) L) :
    Formalism.UG.cT σ (A * B) = Formalism.UG.cT σ B * Formalism.UG.cT σ A := by sorry

alias «GlobalTheory».«Hk3».«VacPhase».«cT_mul'» := P2M_GlobalTheory_Hk3_VacPhase_cT_mul__7eb158d1c4b2
