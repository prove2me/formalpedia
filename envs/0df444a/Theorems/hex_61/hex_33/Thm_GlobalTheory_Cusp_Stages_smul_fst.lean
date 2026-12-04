-- Prove2me | Theorems.hex_61.hex_33.Thm_GlobalTheory_Cusp_Stages_smul_fst
-- name    : GlobalTheory.Cusp.Stages.smul_fst
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:23:29.842363+00:00
-- url     : https://prove2.me/theorems/61332b32-7d36-5c97-81db-95f801aa6a55
-- title:
--   Stages: smul fst
-- statement:
--   The Stages construction uses the smul fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurePreservingConj.lean#L35-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurePreservingConj.lean#L35-L35

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_6b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurePreservingConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.Stages
variable {G : Type} [Group G] (Γ : Subgroup G) {N N' : Subgroup G}
variable {Γ} {hn : ∀ p ∈ N, ∀ n ∈ N', p * n * p⁻¹ ∈ N'}

theorem GlobalTheory.Cusp.Stages.smul_fst (p : pairs Γ hn) (z : N' × N) : ((p • z).1 : G) = p.1.1 * z.1 * (p.1.2 : G)⁻¹ := by sorry
