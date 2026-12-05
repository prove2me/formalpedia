-- Prove2me | Theorems.hex_6c.hex_05.Thm_P2M_GlobalTheory_LeviCut_resT_lpMinor_ge__6827172262f6
-- name    : P2M_GlobalTheory_LeviCut_resT_lpMinor_ge__6827172262f6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:50:19.719962+00:00
-- url     : https://prove2.me/theorems/6c05d2de-a7c1-5b2a-9f1c-dee6bf36d64b
-- title:
--   P2 M Global Theory Levi Cut res T lp Minor ge  6827172262f6: P2 M Global Theory Levi Cut res T lp Minor ge  6827172262f6
-- statement:
--   The P2 M Global Theory Levi Cut res T lp Minor ge  6827172262f6 construction uses the P2 M Global Theory Levi Cut res T lp Minor ge  6827172262f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylHighestWeightRestrictionBlockDiagonal.lean#L97-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylHighestWeightRestrictionBlockDiagonal.lean#L97-L100

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_bf.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylHighestWeightRestrictionBlockDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut

theorem P2M_GlobalTheory_LeviCut_resT_lpMinor_ge__6827172262f6 (p q s u : ℕ) (h1 : s ≤ p + q) (h2 : s ≤ p + q) (hu : u ≤ q) (hs : s = p + u) :
    resT ℚ p q (lpMinor ℚ s h1 h2) = lpMinor ℚ p le_rfl le_rfl ⊗ₜ[ℚ] lpMinor ℚ u hu hu := by sorry

alias «GlobalTheory».«LeviCut».«resT_lpMinor_ge'» := P2M_GlobalTheory_LeviCut_resT_lpMinor_ge__6827172262f6
