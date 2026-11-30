-- Prove2me | Theorems.hex_72.hex_20.Thm_GlobalTheory_T_twistedJacquetKernel_twoBlock_unipotent_le_stages
-- name    : GlobalTheory.T.twistedJacquetKernel_twoBlock_unipotent_le_stages
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:40:36.432514+00:00
-- url     : https://prove2.me/theorems/7220bd2c-db4c-53b7-a2fd-901f66007e97
-- title:
--   T: twisted Jacquet Kernel two Block unipotent le stages
-- statement:
--   The T construction uses the twisted Jacquet Kernel two Block unipotent le stages property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwistedJacquetKernelTwoBlockUnipotentLeStagesStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwistedJacquetKernelTwoBlockUnipotentLeStagesStatement.lean#L6-L7

import Mathlib
import Definitions.hex_8b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistedJacquetKernelTwoBlockUnipotentLeStages
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_b0.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistedJacquetKernelTwoBlockUnipotentLeStagesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twistedJacquetKernel_twoBlock_unipotent_le_stages : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin (r + t)) k) V) (P : Submodule ℂ V), twKer π (unipRad k (two (stdSum (rfl : r + t = r + t)))) 1 ≤ P → (∀ u ∈ unipB k (Fin r), ∀ w, π (emb₂ k (stdSum (rfl : r + t = r + t)) (u, 1)) w - w ∈ P) → (∀ u ∈ unipB k (Fin t), ∀ w, π (emb₂ k (stdSum (rfl : r + t = r + t)) (1, u)) w - w ∈ P) → twKer π (unipB k (Fin (r + t))) 1 ≤ P := by sorry
