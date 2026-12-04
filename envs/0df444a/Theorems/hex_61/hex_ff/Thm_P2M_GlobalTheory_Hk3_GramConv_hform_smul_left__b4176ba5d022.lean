-- Prove2me | Theorems.hex_61.hex_ff.Thm_P2M_GlobalTheory_Hk3_GramConv_hform_smul_left__b4176ba5d022
-- name    : P2M_GlobalTheory_Hk3_GramConv_hform_smul_left__b4176ba5d022
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:33.15248+00:00
-- url     : https://prove2.me/theorems/61ff8ef3-2942-5da3-ba24-d8a35f795c61
-- title:
--   P2 M Global Theory Hk3 Gram Conv hform smul left  b4176ba5d022: P2 M Global Theory Hk3 Gram Conv hform smul left  b4176ba5d022
-- statement:
--   The P2 M Global Theory Hk3 Gram Conv hform smul left  b4176ba5d022 construction uses the P2 M Global Theory Hk3 Gram Conv hform smul left  b4176ba5d022 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GramClassEqOfSigmaHermitianFormBounds.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GramClassEqOfSigmaHermitianFormBounds.lean#L26-L29

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Gam0
import Definitions.hex_5b.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GramClassEqOfSigmaHermitianFormBounds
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
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.GramConv
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem P2M_GlobalTheory_Hk3_GramConv_hform_smul_left__b4176ba5d022 (σ : L →+* L) (hσ : ∀ x, σ (σ x) = x) {n : ℕ} (J : Matrix (Fin n) (Fin n) L) (c : L)
    (u w : Fin n → L) : Formalism.UG.hform σ J (σ c • u) w = c * Formalism.UG.hform σ J u w := by sorry

alias «GlobalTheory».«Hk3».«GramConv».«hform_smul_left'» := P2M_GlobalTheory_Hk3_GramConv_hform_smul_left__b4176ba5d022
