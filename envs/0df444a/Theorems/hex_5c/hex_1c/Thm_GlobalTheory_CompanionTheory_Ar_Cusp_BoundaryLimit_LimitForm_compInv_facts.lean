-- Prove2me | Theorems.hex_5c.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_LimitForm_compInv_facts
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.LimitForm.compInv_facts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:22:28.911694+00:00
-- url     : https://prove2.me/theorems/5c1cd990-61d1-5151-a3ec-dc1c2c975c4c
-- title:
--   Limit Form: comp Inv facts
-- statement:
--   The Limit Form construction uses the comp Inv facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ChartQHermitianAndRealPairing.lean#L63-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ChartQHermitianAndRealPairing.lean#L63-L90

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Definitions.hex_e9.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_be.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIntPreimageOfOrthogonalKernelStatement
import Definitions.hex_a5.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RiemannFormHermitianLatticeStatement
import Definitions.hex_ca.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartQHermitianAndRealPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.LimitForm
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
variable {g : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.LimitForm.compInv_facts (Pr Y : Matrix (Fin g) (Fin g) ℝ) (hPP : Pr * Pr = Pr) (hPT : Prᵀ = Pr)
    (hYT : Yᵀ = Y) (c : ℝ) (hc : 0 < c)
    (hlow : ∀ v : Fin g → ℝ, Pr *ᵥ v = v → c * (v ⬝ᵥ v) ≤ v ⬝ᵥ Y *ᵥ v) :
    (compInv Pr Y)ᵀ = compInv Pr Y ∧ compInv Pr Y * Y * Pr = Pr := by sorry
