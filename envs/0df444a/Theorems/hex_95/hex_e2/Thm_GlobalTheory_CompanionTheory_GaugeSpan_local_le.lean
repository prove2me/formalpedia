-- Prove2me | Theorems.hex_95.hex_e2.Thm_GlobalTheory_CompanionTheory_GaugeSpan_local_le
-- name    : GlobalTheory.CompanionTheory.GaugeSpan.local_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:29.897616+00:00
-- url     : https://prove2.me/theorems/95e2a52e-c499-50b3-9da9-6ed234389461
-- title:
--   Gauge Span: local le
-- statement:
--   The Gauge Span construction uses the local le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteMulSupportBnd.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteMulSupportBnd.lean#L31-L37

import Mathlib
import Definitions.hex_c2.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_GenStable
import Definitions.hex_d3.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteMulSupportBnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaugeSpan
open Ad3 Ad3.GP

theorem GlobalTheory.CompanionTheory.GaugeSpan.local_le {v : Pl} (x y : Qv v) (h : y - x ∈ v.adicCompletionIntegers ℚ) :
    max ‖y‖ 1 ≤ max ‖x‖ 1 := by sorry
