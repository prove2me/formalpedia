-- Prove2me | Theorems.hex_96.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_EigLat_eigenLat_le
-- name    : GlobalTheory.CompanionTheory.Ar.EigLat.eigenLat_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:15:48.451401+00:00
-- url     : https://prove2.me/theorems/96afe15f-2f11-5349-8b01-a63d4475e34c
-- title:
--   Eig Lat: eigen Lat le
-- statement:
--   The Eig Lat construction uses the eigen Lat le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EigenLatticesDifferentStatementHolds.lean#L216-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EigenLatticesDifferentStatementHolds.lean#L216-L257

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

theorem GlobalTheory.CompanionTheory.Ar.EigLat.eigenLat_le [Fintype (E →+* K)] (hc : Fintype.card (E →+* K) = Module.finrank ℚ E)
    (I : Submodule (𝓞 E) (Fin N → E)) (hI : I.FG) (s : E →+* K) :
    eigenLat I s ≤ diffLat s I := by sorry
