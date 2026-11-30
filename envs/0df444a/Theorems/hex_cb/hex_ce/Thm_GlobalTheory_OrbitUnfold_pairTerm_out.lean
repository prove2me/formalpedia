-- Prove2me | Theorems.hex_cb.hex_ce.Thm_GlobalTheory_OrbitUnfold_pairTerm_out
-- name    : GlobalTheory.OrbitUnfold.pairTerm_out
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:04:39.8633+00:00
-- url     : https://prove2.me/theorems/cbce1338-026a-44a9-a564-67a6acb5a388
-- title:
--   Orbit Unfold: pair Term out
-- statement:
--   The Orbit Unfold construction uses the pair Term out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerEqCentralizer.lean#L72-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerEqCentralizer.lean#L72-L77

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

theorem GlobalTheory.OrbitUnfold.pairTerm_out (F : Y → Γ → ℂ) (hF : ∀ (η : Γ) (y : Y) (γ : Γ), F (η • y) (η * γ * η⁻¹) = F y γ)
    (p : Y × ConjSelf Γ) :
    pairTerm F (Quotient.out (Quotient.mk (MulAction.orbitRel Γ (Y × ConjSelf Γ)) p)) = pairTerm F p := by sorry
