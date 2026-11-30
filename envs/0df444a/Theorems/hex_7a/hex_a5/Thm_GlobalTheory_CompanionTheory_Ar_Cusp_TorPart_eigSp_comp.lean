-- Prove2me | Theorems.hex_7a.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_eigSp_comp
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.TorPart.eigSp_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:54:52.856246+00:00
-- url     : https://prove2.me/theorems/7aa55ca6-0639-599b-b75e-0f096ee906a3
-- title:
--   Tor Part: eig Sp comp
-- statement:
--   The Tor Part construction uses the eig Sp comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogIndexOfOrthogonalFamily.lean#L473-L477
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogIndexOfOrthogonalFamily.lean#L473-L477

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

theorem GlobalTheory.CompanionTheory.Ar.Cusp.TorPart.eigSp_comp (ρ : 𝓞 E →+* Module.End L V) (t : E →+* L) :
    eigSp ρ (t.comp (algebraMap (𝓞 E) E)) = HT.eigSp ρ t := by sorry
