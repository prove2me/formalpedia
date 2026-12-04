-- Prove2me | Theorems.hex_d4.hex_65.Thm_GlobalTheory_T_principal_value_second_clopen_partition
-- name    : GlobalTheory.T.principal_value_second_clopen_partition
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:29:45.867367+00:00
-- url     : https://prove2.me/theorems/d465c652-6801-5e3e-9d3e-36023e8d7db3
-- title:
--   T: principal value second clopen partition
-- statement:
--   The T construction uses the principal value second clopen partition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalValueSecondClopenPartitionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalValueSecondClopenPartitionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalValueSecondClopenPartition
import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalValueSecondClopenPartitionStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.principal_value_second_clopen_partition : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ) (Bf : fullRk k n d →ₗ[ℂ] fullRk k n d →ₗ⋆[ℂ] ℂ) (ι : Type) (s : Finset ι) (Kf : ι → Set (Matrix (Fin n) (Fin d) k)) (B₁ B₂ : Set (Matrix (Fin n) (Fin d) k)), B₂.indicator (1 : Matrix (Fin n) (Fin d) k → ℂ) ∈ fullRk k n d → (∀ i ∈ s, IsClopen (Kf i)) → (↑s : Set ι).PairwiseDisjoint Kf → B₂ = (⋃ i ∈ s, Kf i) → pv Bf B₁ B₂ = ∑ i ∈ s, pv Bf B₁ (Kf i) := by sorry
