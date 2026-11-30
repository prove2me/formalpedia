-- Prove2me | Theorems.hex_8b.hex_93.Thm_GlobalTheory_OrbitUnfold_pairTerm_smul
-- name    : GlobalTheory.OrbitUnfold.pairTerm_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:38:03.129752+00:00
-- url     : https://prove2.me/theorems/8b935930-2c0e-5330-a409-b2ea28aacfb9
-- title:
--   Orbit Unfold: pair Term smul
-- statement:
--   The Orbit Unfold construction uses the pair Term smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerEqCentralizer.lean#L64-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerEqCentralizer.lean#L64-L70

import Mathlib
import Definitions.hex_f5.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEqCentralizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OrbitUnfold
open ConjSelf
variable {Γ Y : Type} [Group Γ] [MulAction Γ Y]

theorem GlobalTheory.OrbitUnfold.pairTerm_smul (F : Y → Γ → ℂ) (hF : ∀ (η : Γ) (y : Y) (γ : Γ), F (η • y) (η * γ * η⁻¹) = F y γ)
    (η : Γ) (p : Y × ConjSelf Γ) : pairTerm F (η • p) = pairTerm F p := by sorry
