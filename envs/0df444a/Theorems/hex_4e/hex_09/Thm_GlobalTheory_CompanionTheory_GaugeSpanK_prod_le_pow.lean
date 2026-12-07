-- Prove2me | Theorems.hex_4e.hex_09.Thm_GlobalTheory_CompanionTheory_GaugeSpanK_prod_le_pow
-- name    : GlobalTheory.CompanionTheory.GaugeSpanK.prod_le_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:31:34.431893+00:00
-- url     : https://prove2.me/theorems/4e094873-63a3-5db5-ba98-85d91b2bd635
-- title:
--   Gauge Span K: prod le pow
-- statement:
--   The Gauge Span K construction uses the prod le pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaugeSmul.lean#L97-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaugeSmul.lean#L97-L100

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

theorem GlobalTheory.CompanionTheory.GaugeSpanK.prod_le_pow (f : InfinitePlace K → ℝ) (M : ℝ) (h0 : ∀ w, 0 ≤ f w) (hM : ∀ w, f w ≤ M) :
    ∏ w : InfinitePlace K, f w ^ w.mult ≤ M ^ ∑ w : InfinitePlace K, w.mult := by sorry
