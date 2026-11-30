-- Prove2me | Theorems.hex_ae.hex_4e.Thm_GlobalTheory_T_exists_extend_linearIndependent_of_span
-- name    : GlobalTheory.T.exists_extend_linearIndependent_of_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:11:21.25827+00:00
-- url     : https://prove2.me/theorems/ae4e7741-469a-5ecf-b8ab-70fb0555efab
-- title:
--   T: exists extend linear Independent of span
-- statement:
--   The T construction uses the exists extend linear Independent of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsExtendLinearIndependentOfSpanStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsExtendLinearIndependentOfSpanStatement.lean#L9-L10

import Mathlib
import Definitions.hex_ab.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsExtendLinearIndependentOfSpan
import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_53.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsExtendLinearIndependentOfSpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_extend_linearIndependent_of_span : ∀ (g m r : ℕ) (w : Fin r → Fin g → ℂ) (b : Fin m → Fin g → ℂ), LinearIndependent ℂ w → LinearIndependent ℂ b → (∀ a, w a ∈ Submodule.span ℂ (Set.range b)) → ∃ (k : ℕ) (J : Fin k → Fin m), r + k = m ∧ LinearIndependent ℂ (Fin.append w (fun j => b (J j))) := by sorry
