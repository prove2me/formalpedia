-- Prove2me | Theorems.hex_c7.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_NzCont_span_charVec
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.NzCont.span_charVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:43:08.742891+00:00
-- url     : https://prove2.me/theorems/c770260c-bf13-58ea-9c4c-c861c22625b2
-- title:
--   Nz Cont: span char Vec
-- statement:
--   The Nz Cont construction uses the span char Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ContinuousCuspNormFamily.lean#L38-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ContinuousCuspNormFamily.lean#L38-L56

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_37.hex_33.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousCuspNormFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.NzCont
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.NzCont.span_charVec : Submodule.span ℂ (Set.range (charVec (E := E))) = ⊤ := by sorry
