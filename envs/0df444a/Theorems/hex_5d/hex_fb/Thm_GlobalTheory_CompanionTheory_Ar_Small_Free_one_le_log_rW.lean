-- Prove2me | Theorems.hex_5d.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Small_Free_one_le_log_rW
-- name    : GlobalTheory.CompanionTheory.Ar.Small.Free.one_le_log_rW
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:01:05.67503+00:00
-- url     : https://prove2.me/theorems/5dfb3d74-bc59-5a27-a8a1-625080031331
-- title:
--   Free: one le log r W
-- statement:
--   The Free construction uses the one le log r W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginWeightFree.lean#L109-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginWeightFree.lean#L109-L110

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_fa.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumFundCoMulSumIic
import Definitions.hex_26.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_GenericComplexPoint
import Definitions.hex_19.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginWeightIdentityStatement
import Definitions.hex_f0.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginDegreeCountStatement
import Definitions.hex_2b.hex_38.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginDegreeCountAltBis
import Definitions.hex_7c.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginWeightComparisonStatement
import Definitions.hex_c7.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginWeightComparisonShiftStatement
import Definitions.hex_0f.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginMultiplicityBoundStatement
import Definitions.hex_e6.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalMultihomogQuotientExistsStatement
import Definitions.hex_5d.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginWeightFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Small.Fund
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.Free
variable {e : ℕ} {σ : Type}

theorem GlobalTheory.CompanionTheory.Ar.Small.Free.one_le_log_rW (S : PB.AnSys e σ) (y : S.X) : (1 : ℝ) ≤ Real.log (rW S.L S.s y) := by sorry
