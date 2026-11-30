-- Prove2me | Theorems.hex_51.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_mem_oSpan_iff
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.TorPart.mem_oSpan_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:54:50.335755+00:00
-- url     : https://prove2.me/theorems/51e7649e-ced2-5067-9434-a1a2ffe0f4f5
-- title:
--   Tor Part: mem o Span iff
-- statement:
--   The Tor Part construction uses the mem o Span iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogIndexOfOrthogonalFamily.lean#L75-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogIndexOfOrthogonalFamily.lean#L75-L98

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_ee.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentLatIndex
import Definitions.hex_48.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHoldsStatement
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
open NumberField GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {E L V : Type} [Field E] [NumberField E] [Field L] [AddCommGroup V] [Module L V]
variable [Fintype (E →+* L)]
variable [CharZero L]
omit [Fintype (E →+* L)] [CharZero L]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.TorPart.mem_oSpan_iff (ρ : 𝓞 E →+* Module.End L V) {r : ℕ} (v : Fin r → V) (y : V) :
    y ∈ oSpan ρ v ↔ ∃ c : Fin r → 𝓞 E, y = ∑ a, ρ (c a) (v a) := by sorry
