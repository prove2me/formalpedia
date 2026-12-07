-- Prove2me | Theorems.hex_b8.hex_7c.Thm_GlobalTheory_SemiMean_isClosed_of_cocompact
-- name    : GlobalTheory.SemiMean.isClosed_of_cocompact
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:26:00.190891+00:00
-- url     : https://prove2.me/theorems/b87cbdda-90c0-5215-a8fc-278d423239e2
-- title:
--   Semi Mean: is Closed of cocompact
-- statement:
--   The Semi Mean construction uses the is Closed of cocompact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMulRightInvariantSemi.lean#L18-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMulRightInvariantSemi.lean#L18-L35

import Mathlib
import Definitions.hex_87.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SemidirectHaarMeasureFundamentalDomain
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_0d.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocompactLatticeUnitCovolume
import Definitions.hex_0f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantSemi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Unf.SemiFd
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.SemiMean
variable {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  [SecondCountableTopology K] [T2Space K] [MeasurableSpace K] [BorelSpace K]

theorem GlobalTheory.SemiMean.isClosed_of_cocompact (Γ N : Subgroup G) [DiscreteTopology Γ]
    (hc : ∃ C : Set N, IsCompact C ∧ ∀ n : N, ∃ γ ∈ Γ.subgroupOf N, γ * n ∈ C) : IsClosed (N : Set G) := by sorry
