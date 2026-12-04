-- Prove2me | Theorems.hex_af.hex_a6.Thm_P2M_GlobalTheory_Hk3_VacPhase_cT_add__3cde422ba684
-- name    : P2M_GlobalTheory_Hk3_VacPhase_cT_add__3cde422ba684
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:55:55.128045+00:00
-- url     : https://prove2.me/theorems/afa628f4-5d10-5001-b658-d55a0c5912e2
-- title:
--   P2 M Global Theory Hk3 Vac Phase c T add  3cde422ba684: P2 M Global Theory Hk3 Vac Phase c T add  3cde422ba684
-- statement:
--   The P2 M Global Theory Hk3 Vac Phase c T add  3cde422ba684 construction uses the P2 M Global Theory Hk3 Vac Phase c T add  3cde422ba684 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/VacuumPhaseSubTraceMemIntegers.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/VacuumPhaseSubTraceMemIntegers.lean#L24-L26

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

theorem P2M_GlobalTheory_Hk3_VacPhase_cT_add__3cde422ba684 (σ : L →+* L) {a b : ℕ} (A B : Matrix (Fin a) (Fin b) L) :
    Formalism.UG.cT σ (A + B) = Formalism.UG.cT σ A + Formalism.UG.cT σ B := by sorry

alias «GlobalTheory».«Hk3».«VacPhase».«cT_add'» := P2M_GlobalTheory_Hk3_VacPhase_cT_add__3cde422ba684
