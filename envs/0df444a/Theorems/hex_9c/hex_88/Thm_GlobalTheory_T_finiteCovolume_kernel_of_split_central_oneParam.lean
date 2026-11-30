-- Prove2me | Theorems.hex_9c.hex_88.Thm_GlobalTheory_T_finiteCovolume_kernel_of_split_central_oneParam
-- name    : GlobalTheory.T.finiteCovolume_kernel_of_split_central_oneParam
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:22:49.575817+00:00
-- url     : https://prove2.me/theorems/9c88e15a-e8cc-56e8-9a16-f992f47e7002
-- title:
--   T: finite Covolume kernel of split central one Param
-- statement:
--   The T construction uses the finite Covolume kernel of split central one Param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCovolumeKernelOfSplitCentralOneParamStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCovolumeKernelOfSplitCentralOneParamStatement.lean#L6-L7

import Mathlib
import Definitions.hex_e4.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeKernelOfSplitCentralOneParam
import Mathlib
import Definitions.hex_b2.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeKernelOfSplitCentralOneParamStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finiteCovolume_kernel_of_split_central_oneParam : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (H Γ Λ : Subgroup G) (s : G → ℝ) (c : ℝ → G), Continuous s → (∀ g h, s (g * h) = s g + s h) → Continuous c → (∀ x y, c (x + y) = c x * c y) → (∀ t g, c t * g = g * c t) → (∀ t, s (c t) = t) → (∀ g, g ∈ H ↔ s g = 0) → Γ ≤ H → Λ = Γ ⊔ Subgroup.zpowers (c 1) → DiscreteTopology Λ → (∀ (ν : Measure G) (D : Set G), ν.IsHaarMeasure → IsFundamentalDomain Λ D ν → ν D ≠ ⊤) → ∀ (π : Measure H) (D : Set H), π.IsHaarMeasure → IsFundamentalDomain (Γ.subgroupOf H) D π → π D ≠ ⊤ := by sorry
