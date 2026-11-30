-- Prove2me | Theorems.hex_63.hex_d8.Thm_GlobalTheory_PsType_twKer_unipB_le_of_stages
-- name    : GlobalTheory.PsType.twKer_unipB_le_of_stages
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:00:12.988365+00:00
-- url     : https://prove2.me/theorems/63d89278-6b2e-47ca-ba1e-978f3034b2fa
-- title:
--   Ps Type: tw Ker unip B le of stages
-- statement:
--   The Ps Type construction uses the tw Ker unip B le of stages property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwistedJacquetKernelTwoBlockUnipotentLeStages.lean#L8-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwistedJacquetKernelTwoBlockUnipotentLeStages.lean#L8-L35

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_8b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistedJacquetKernelTwoBlockUnipotentLeStages
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
open GlobalTheory GlobalTheory.PsType

theorem GlobalTheory.PsType.twKer_unipB_le_of_stages : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin (r + t)) k) V) (P : Submodule ℂ V), twKer π (unipRad k (two (stdSum (rfl : r + t = r + t)))) 1 ≤ P → (∀ u ∈ unipB k (Fin r), ∀ w, π (emb₂ k (stdSum (rfl : r + t = r + t)) (u, 1)) w - w ∈ P) → (∀ u ∈ unipB k (Fin t), ∀ w, π (emb₂ k (stdSum (rfl : r + t = r + t)) (1, u)) w - w ∈ P) → twKer π (unipB k (Fin (r + t))) 1 ≤ P := by sorry
