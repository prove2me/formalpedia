-- Prove2me | Theorems.hex_aa.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_exists_linearMap_of_independent
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.TorPart.exists_linearMap_of_independent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:54:52.240602+00:00
-- url     : https://prove2.me/theorems/aac57098-cc3a-58f3-80f2-96dd01b5a9b1
-- title:
--   Tor Part: exists linear Map of independent
-- statement:
--   The Tor Part construction uses the exists linear Map of independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogIndexOfOrthogonalFamily.lean#L259-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogIndexOfOrthogonalFamily.lean#L259-L268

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
omit [NumberField E] [Fintype (E →+* L)] [CharZero L]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.TorPart.exists_linearMap_of_independent {W : Type} [AddCommGroup W] [Module L W] {n : ℕ} {e : Fin n → V}
    (he : LinearIndependent L e) (g : Fin n → W) : ∃ G : V →ₗ[L] W, ∀ j, G (e j) = g j := by sorry
