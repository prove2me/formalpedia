-- Prove2me | Theorems.hex_a2.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_EigLat_tmap_single
-- name    : GlobalTheory.CompanionTheory.Ar.EigLat.tmap_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:15:48.277991+00:00
-- url     : https://prove2.me/theorems/a21e4256-30b2-52b5-abff-727384707ff0
-- title:
--   Eig Lat: tmap single
-- statement:
--   The Eig Lat construction uses the tmap single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EigenLatticesDifferentStatementHolds.lean#L120-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EigenLatticesDifferentStatementHolds.lean#L120-L126

import Mathlib
import Definitions.hex_51.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_EigenLatDifferent
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_fa.hex_96.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_GeneralBFactThird
import Definitions.hex_be.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.EigLat
open NumberField GroundTheory.Heights₂.Heights.NineStatements GlobalTheory.CompanionTheory.Ar
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.EigLat.tmap_single [DecidableEq (E →+* K)] (φ : Fin N → E) (s : E →+* K) (w : Fin N → K) :
    tmap φ (Pi.single s w : (E →+* K) → Fin N → K) = Pi.single s (∑ n, s (φ n) * w n) := by sorry
