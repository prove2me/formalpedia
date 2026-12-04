-- Prove2me | Theorems.hex_76.hex_58.Thm_P2M_GlobalTheory_Hk3_GramConv_hform_smul_right__28c89bf35011
-- name    : P2M_GlobalTheory_Hk3_GramConv_hform_smul_right__28c89bf35011
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:48.601688+00:00
-- url     : https://prove2.me/theorems/7658a336-c150-5f7e-be67-9ded10beb3be
-- title:
--   P2 M Global Theory Hk3 Gram Conv hform smul right  28c89bf35011: P2 M Global Theory Hk3 Gram Conv hform smul right  28c89bf35011
-- statement:
--   The P2 M Global Theory Hk3 Gram Conv hform smul right  28c89bf35011 construction uses the P2 M Global Theory Hk3 Gram Conv hform smul right  28c89bf35011 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GramClassEqOfSigmaHermitianFormBounds.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GramClassEqOfSigmaHermitianFormBounds.lean#L21-L24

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

theorem P2M_GlobalTheory_Hk3_GramConv_hform_smul_right__28c89bf35011 (σ : L →+* L) {n : ℕ} (J : Matrix (Fin n) (Fin n) L) (c : L) (u w : Fin n → L) :
    Formalism.UG.hform σ J u (c • w) = c * Formalism.UG.hform σ J u w := by sorry

alias «GlobalTheory».«Hk3».«GramConv».«hform_smul_right'» := P2M_GlobalTheory_Hk3_GramConv_hform_smul_right__28c89bf35011
