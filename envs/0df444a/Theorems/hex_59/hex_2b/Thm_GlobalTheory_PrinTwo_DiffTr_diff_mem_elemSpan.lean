-- Prove2me | Theorems.hex_59.hex_2b.Thm_GlobalTheory_PrinTwo_DiffTr_diff_mem_elemSpan
-- name    : GlobalTheory.PrinTwo.DiffTr.diff_mem_elemSpan
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:56:36.146991+00:00
-- url     : https://prove2.me/theorems/592bc107-ca21-4463-b328-4a3aff245709
-- title:
--   Diff Tr: diff mem elem Span
-- statement:
--   The Diff Tr construction uses the diff mem elem Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslateDifferenceMemSpan.lean#L139-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslateDifferenceMemSpan.lean#L139-L142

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

theorem GlobalTheory.PrinTwo.DiffTr.diff_mem_elemSpan : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (Φ : k → ℂ), GlobalTheory.PrinTwo.IsLC Φ → GlobalTheory.PrinTwo.IsEvRad Φ →
    ∀ y : k, (fun x => Φ (x + y) - Φ x) ∈ GlobalTheory.PrinTwo.elemSpan k := by sorry
