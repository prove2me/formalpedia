-- Prove2me | Theorems.hex_86.hex_07.Thm_GlobalTheory_CuspAE_mem_of_forall_Rop_mem
-- name    : GlobalTheory.CuspAE.mem_of_forall_Rop_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:22:23.86483+00:00
-- url     : https://prove2.me/theorems/86076bc9-5e61-59b7-9ca2-61c516c45286
-- title:
--   Cusp AE: mem of forall Rop mem
-- statement:
--   The Cusp AE construction uses the mem of forall Rop mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ContinuousSetIntegralConstTermOn.lean#L172-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ContinuousSetIntegralConstTermOn.lean#L172-L196

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_10.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousIntegralInvMulOfLocallyIntegrable
import Definitions.hex_93.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemExtSubSpanDepth
import Definitions.hex_3b.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConstantTermAlongFlagEqZeroOfCuspidalStatement
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousSetIntegralConstTermOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CuspAE
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {Γ N : Subgroup G} [DiscreteTopology Γ]
  {μ : Measure G} [μ.IsHaarMeasure] {φ : G → ℂ} {S : Set G}
variable [LocallyCompactSpace N]
variable [μ.IsMulRightInvariant]
omit [LocallyCompactSpace N]

theorem GlobalTheory.CuspAE.mem_of_forall_Rop_mem {W : Submodule ℂ (L2 Γ μ)} (hW : IsClosed (W : Set (L2 Γ μ))) {F : L2 Γ μ}
    (h : ∀ f : G → ℂ, Continuous f → HasCompactSupport f → Rop Γ μ f F ∈ W) : F ∈ W := by sorry
