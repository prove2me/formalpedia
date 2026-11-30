-- Prove2me | Theorems.hex_65.hex_9e.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_ind_of_not
-- name    : PositivityTheory.PlacePermOperatorBicommutantSpan.ind_of_not
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T19:36:26.145351+00:00
-- url     : https://prove2.me/theorems/659e0033-3c18-414e-9f0e-7c74c21f2315
-- title:
--   Place Perm Operator Bicommutant Span: ind of not
-- statement:
--   The Place Perm Operator Bicommutant Span construction uses the ind of not property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ThetaDilations/IsOpenCoset.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ThetaDilations/IsOpenCoset.lean#L23-L24

import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_bf.hex_c6.Def_Development_WeilBound_CoreStatements_ThetaDilations_IsOpenCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Set
open scoped ENNReal ComplexConjugate
noncomputable section
open PositivityTheory PositivityTheory.PlacePermOperatorBicommutantSpan
open GlobalTheory.CompanionTheory.SW.Core
variable {V : Type} [AddCommGroup V] [TopologicalSpace V]
omit [TopologicalSpace V]

theorem PositivityTheory.PlacePermOperatorBicommutantSpan.ind_of_not {a x : V} {L : AddSubgroup V} (h : x - a ∉ L) : ind a L x = 0 := by sorry
