-- Prove2me | Theorems.hex_6a.hex_5e.Thm_GlobalTheory_OrbitUnfold_finite_support_pairTerm
-- name    : GlobalTheory.OrbitUnfold.finite_support_pairTerm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:01:19.245849+00:00
-- url     : https://prove2.me/theorems/6a5e4cbd-1c50-483a-931e-af6a47cc0ad0
-- title:
--   Orbit Unfold: finite support pair Term
-- statement:
--   The Orbit Unfold construction uses the finite support pair Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSupportStabilizerWeightedPairTerm.lean#L8-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSupportStabilizerWeightedPairTerm.lean#L8-L38

import Mathlib
import Definitions.hex_f5.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEqCentralizer
import Definitions.hex_7d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSupportStabilizerWeightedPairTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.OrbitUnfold GlobalTheory.OrbitUnfold.ConjSelf
open GlobalTheory GlobalTheory.OrbitUnfold

theorem GlobalTheory.OrbitUnfold.finite_support_pairTerm :
    ∀ {Γ Y : Type} [Group Γ] [MulAction Γ Y] (F : Y → Γ → ℂ),
      (∀ (η : Γ) (y : Y) (γ : Γ), F (η • y) (η * γ * η⁻¹) = F y γ) →
      (∀ y : Y, (Function.support (F y)).Finite) →
      {o : MulAction.orbitRel.Quotient Γ Y | ∃ γ, F (Quotient.out o) γ ≠ 0}.Finite →
      (Function.support (fun o : MulAction.orbitRel.Quotient Γ (Y × ConjSelf Γ) =>
        pairTerm F (Quotient.out o))).Finite := by sorry
