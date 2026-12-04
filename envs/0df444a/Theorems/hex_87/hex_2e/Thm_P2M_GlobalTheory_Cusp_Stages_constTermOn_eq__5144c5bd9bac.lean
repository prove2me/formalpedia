-- Prove2me | Theorems.hex_87.hex_2e.Thm_P2M_GlobalTheory_Cusp_Stages_constTermOn_eq__5144c5bd9bac
-- name    : P2M_GlobalTheory_Cusp_Stages_constTermOn_eq__5144c5bd9bac
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:23:06.021482+00:00
-- url     : https://prove2.me/theorems/872e8458-232a-5bd2-8b39-e67e2f823521
-- title:
--   P2 M Global Theory Cusp Stages const Term On eq  5144c5bd9bac: P2 M Global Theory Cusp Stages const Term On eq  5144c5bd9bac
-- statement:
--   The P2 M Global Theory Cusp Stages const Term On eq  5144c5bd9bac construction uses the P2 M Global Theory Cusp Stages const Term On eq  5144c5bd9bac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurePreservingConj.lean#L74-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurePreservingConj.lean#L74-L79

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_6b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurePreservingConj
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real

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
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {Γ N N' : Subgroup G} [DiscreteTopology Γ] [LocallyCompactSpace N]
  [LocallyCompactSpace N']

theorem P2M_GlobalTheory_Cusp_Stages_constTermOn_eq__5144c5bd9bac {μ : Measure N} [μ.IsHaarMeasure] {𝓕 : Set N} (h : IsFundamentalDomain (Γ.subgroupOf N) 𝓕 μ)
    {φ : G → ℂ} {x : G} (hφ : LeftInv (Γ.subgroupOf N) fun n : N => φ (n * x)) :
    constTermOn Γ N φ x = (μ.real 𝓕)⁻¹ • ∫ n in 𝓕, φ (n * x) ∂μ := by sorry

alias «GlobalTheory».«Cusp».«Stages».«constTermOn_eq'» := P2M_GlobalTheory_Cusp_Stages_constTermOn_eq__5144c5bd9bac
