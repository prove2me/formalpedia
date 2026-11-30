-- Prove2me | Theorems.hex_b7.hex_be.Thm_GroundTheory_Automorphic_UnitaryRep_cyclicSubspace_le
-- name    : GroundTheory.Automorphic.UnitaryRep.cyclicSubspace_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T00:41:49.128801+00:00
-- url     : https://prove2.me/theorems/b7be0aea-ddaa-4f90-9318-e62c5dcf0191
-- title:
--   Unitary Rep: cyclic Subspace le
-- statement:
--   The Unitary Rep construction uses the cyclic Subspace le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DiscreteSpectrumAbstract.lean#L201-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DiscreteSpectrumAbstract.lean#L201-L204

import Mathlib
import Definitions.hex_75.hex_47.Def_GroundTheory_AutomorphicForms_UnitaryRepresentations
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryRep
open MeasureTheory Filter Topology Module End
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
noncomputable section
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (π : UnitaryRep G H) (μ : Measure G)
variable {π μ}
omit [MeasurableSpace G] [OpensMeasurableSpace G]

theorem GroundTheory.Automorphic.UnitaryRep.cyclicSubspace_le {v : H} {V : Submodule ℂ H} (hcl : IsClosed (V : Set H))
    (hV : π.IsInvariant V) (hv : v ∈ V) : π.cyclicSubspace v ≤ V := by sorry
