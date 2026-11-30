-- Prove2me | Theorems.hex_c8.hex_5b.Thm_GlobalTheory_PrinTwo_DiffTr_mem_ballSub
-- name    : GlobalTheory.PrinTwo.DiffTr.mem_ballSub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:57:37.376796+00:00
-- url     : https://prove2.me/theorems/c85b88ac-6d74-4f3c-9910-171e0f45251b
-- title:
--   Diff Tr: mem ball Sub
-- statement:
--   The Diff Tr construction uses the mem ball Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslateDifferenceMemSpan.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslateDifferenceMemSpan.lean#L31-L32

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

theorem GlobalTheory.PrinTwo.DiffTr.mem_ballSub (r : kˣ) (z : k) : z ∈ ballSub r ↔ valuation k z ≤ valuation k (r : k) := by sorry
