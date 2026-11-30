-- Prove2me | Theorems.hex_bd.hex_48.Thm_GlobalTheory_RootHs_rootUnique
-- name    : GlobalTheory.RootHs.rootUnique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:48:19.600187+00:00
-- url     : https://prove2.me/theorems/bd488c27-ec8b-59f2-860e-1226482501b8
-- title:
--   Root Hs: root Unique
-- statement:
--   The Root Hs construction uses the root Unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHolomorphicRootUpperHalfPlaneOfOrderDvd.lean#L81-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHolomorphicRootUpperHalfPlaneOfOrderDvd.lean#L81-L103

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_1c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRootBallOfAnalyticOrderDvd
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHolomorphicRootUpperHalfPlaneOfOrderDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.KZ
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.RootHs
open Metric Complex

theorem GlobalTheory.RootHs.rootUnique : ∀ (U : Set ℂ) (g₁ g₂ : ℂ → ℂ) (m : ℕ) (z₀ : ℂ), 0 < m → IsOpen U → IsPreconnected U →
    DifferentiableOn ℂ g₁ U → DifferentiableOn ℂ g₂ U → (∀ z ∈ U, g₁ z ^ m = g₂ z ^ m) → z₀ ∈ U →
    g₁ z₀ = g₂ z₀ → g₁ z₀ ≠ 0 → Set.EqOn g₁ g₂ U := by sorry
