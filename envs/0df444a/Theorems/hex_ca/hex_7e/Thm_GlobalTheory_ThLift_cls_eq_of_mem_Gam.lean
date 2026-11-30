-- Prove2me | Theorems.hex_ca.hex_7e.Thm_GlobalTheory_ThLift_cls_eq_of_mem_Gam
-- name    : GlobalTheory.ThLift.cls_eq_of_mem_Gam
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:46:56.213502+00:00
-- url     : https://prove2.me/theorems/ca7e88d6-601e-5bcc-8b3a-08f7c634ac7c
-- title:
--   Th Lift: cls eq of mem Gam
-- statement:
--   The Th Lift construction uses the cls eq of mem Gam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsInvariantLift.lean#L234-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsInvariantLift.lean#L234-L278

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInvariantLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory GlobalTheory.ThLift

theorem GlobalTheory.ThLift.cls_eq_of_mem_Gam : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (N l w n : ℕ) [Fact l.Prime]
    (b : X.Fn l), b ∈ X.B N l w → ∀ (f : X.Kˣ), AdicCompletion.eval (idl l) (X.Kl l) n (b ![1, 0]) = X.cls l n f →
    ∀ γ ∈ Gam N l, ∀ s : ℤ, ((en γ 0 0 : ℤ) : ZMod (l ^ n)) = s → ((en γ 1 0 : ℤ) : ZMod (l ^ n)) = 0 →
    ∀ g : X.Kˣ, X.cls l n g = s ^ w • X.cls l n f →
    X.cls l n f = X.cls l n (Units.map (X.sl (ofSL γ)).toRingEquiv.toMonoidHom g) := by sorry
