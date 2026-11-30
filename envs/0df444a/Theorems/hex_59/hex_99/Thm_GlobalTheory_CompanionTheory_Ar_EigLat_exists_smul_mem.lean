-- Prove2me | Theorems.hex_59.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_EigLat_exists_smul_mem
-- name    : GlobalTheory.CompanionTheory.Ar.EigLat.exists_smul_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:15:17.453831+00:00
-- url     : https://prove2.me/theorems/5999ecbc-b6c2-5476-bcc5-599e816215b6
-- title:
--   Eig Lat: exists smul mem
-- statement:
--   The Eig Lat construction uses the exists smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EigenLatticesDifferentStatementHolds.lean#L128-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EigenLatticesDifferentStatementHolds.lean#L128-L131

import Mathlib
import Definitions.hex_51.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_EigenLatDifferent
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_fa.hex_96.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_GeneralBFactThird
import Definitions.hex_be.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHolds
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_exists_smul_mem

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

theorem GlobalTheory.CompanionTheory.Ar.EigLat.exists_smul_mem (I : Submodule (𝓞 E) (Fin N → E)) {v : Fin N → E}
    (hv : v ∈ Submodule.span E (I : Set (Fin N → E))) :
    ∃ d : 𝓞 E, d ≠ 0 ∧ d • v ∈ I := by sorry
