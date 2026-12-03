-- Prove2me | Theorems.hex_da.hex_74.Thm_GlobalTheory_CompanionTheory_JacquetBridge_hasFiniteLength_jacU_of_labelling
-- name    : GlobalTheory.CompanionTheory.JacquetBridge.hasFiniteLength_jacU_of_labelling
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T07:06:03.103284+00:00
-- url     : https://prove2.me/theorems/da74c47e-df0d-565f-a1c9-f0698c3d8b2e
-- title:
--   Jacquet Bridge: has Finite Length jac U of labelling
-- statement:
--   The Jacquet Bridge construction uses the has Finite Length jac U of labelling property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/JacquetModuleFiniteLength.lean#L69-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/JacquetModuleFiniteLength.lean#L69-L96

import Mathlib
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_c6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductionFiniteLength
import Definitions.hex_96.hex_fa.Def_GroundTheory_AutomorphicForms_FiniteLength
import Definitions.hex_97.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLength
import Theorems.hex_82.hex_49.Thm_GroundTheory_Automorphic_IsSubquotient_jacquetRep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.JacquetBlocks
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JacquetBridge
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)]
  [∀ a, DecidableEq (m a)] {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.JacquetBridge.hasFiniteLength_jacU_of_labelling (e : (Σ a, m a) ≃ Fin N) {β : Fin N → ℕ}
    (hβ : ∀ i j, β i < β j ↔ blk e i < blk e j) (π : Representation ℂ (GL (Fin N) k) V)
    (h : HasFiniteLength (GroundTheory.Automorphic.Parabolic.jacquetRep k N β π)) :
    HasFiniteLength (jacU e π) := by sorry
