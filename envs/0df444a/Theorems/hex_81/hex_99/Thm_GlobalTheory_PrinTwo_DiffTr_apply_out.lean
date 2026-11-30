-- Prove2me | Theorems.hex_81.hex_99.Thm_GlobalTheory_PrinTwo_DiffTr_apply_out
-- name    : GlobalTheory.PrinTwo.DiffTr.apply_out
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:55:45.68851+00:00
-- url     : https://prove2.me/theorems/8199c740-a458-4827-b842-ab28ebe1fb04
-- title:
--   Diff Tr: apply out
-- statement:
--   The Diff Tr construction uses the apply out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslateDifferenceMemSpan.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslateDifferenceMemSpan.lean#L40-L47

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_87.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateDifferenceMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.DiffTr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PrinTwo.DiffTr.apply_out (r : kˣ) (Φ : k → ℂ)
    (hr : ∀ x y : k, valuation k y ≤ valuation k (r : k) → Φ (x + y) = Φ x) (x : k) :
    Φ (Quotient.out (QuotientAddGroup.mk x : k ⧸ ballSub r)) = Φ x := by sorry
