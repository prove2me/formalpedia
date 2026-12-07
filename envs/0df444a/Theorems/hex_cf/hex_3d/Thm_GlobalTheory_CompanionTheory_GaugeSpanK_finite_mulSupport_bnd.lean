-- Prove2me | Theorems.hex_cf.hex_3d.Thm_GlobalTheory_CompanionTheory_GaugeSpanK_finite_mulSupport_bnd
-- name    : GlobalTheory.CompanionTheory.GaugeSpanK.finite_mulSupport_bnd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:47.433312+00:00
-- url     : https://prove2.me/theorems/cf3db8c9-4d9e-5039-8a13-4606af0ce4c5
-- title:
--   Gauge Span K: finite mul Support bnd
-- statement:
--   The Gauge Span K construction uses the finite mul Support bnd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaugeSmul.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaugeSmul.lean#L23-L28

import Mathlib
import Definitions.hex_85.hex_7a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteGlobalStability_GenStable
import Definitions.hex_66.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaugeSmul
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
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaugeSpanK
open Ad3 Ad3.K Ad3.K.GPK
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.GaugeSpanK.finite_mulSupport_bnd (y : FiniteAdeleRing (𝓞 K) K) :
    (Function.mulSupport fun v : PlK K => max ‖y v‖ 1).Finite := by sorry
