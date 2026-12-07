-- Prove2me | Theorems.hex_69.hex_43.Thm_GlobalTheory_CompanionTheory_GaugeSpan_finite_mulSupport_bnd
-- name    : GlobalTheory.CompanionTheory.GaugeSpan.finite_mulSupport_bnd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:01.365493+00:00
-- url     : https://prove2.me/theorems/69436559-7b06-5baa-92be-a536e1507b9e
-- title:
--   Gauge Span: finite mul Support bnd
-- statement:
--   The Gauge Span construction uses the finite mul Support bnd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteMulSupportBnd.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteMulSupportBnd.lean#L20-L25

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

theorem GlobalTheory.CompanionTheory.GaugeSpan.finite_mulSupport_bnd (y : FiniteAdeleRing (𝓞 ℚ) ℚ) :
    (Function.mulSupport fun v : Pl => max ‖y v‖ 1).Finite := by sorry
