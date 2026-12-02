-- Prove2me | Theorems.hex_63.hex_87.Thm_AnalyticReference_An_fs_single_h
-- name    : AnalyticReference.An.fs_single_h
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:14:31.503183+00:00
-- url     : https://prove2.me/theorems/63877103-f063-5504-ab70-fb8d47e0451e
-- title:
--   An: fs single h
-- statement:
--   The An construction uses the fs single h property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/IsPosPotBlock.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/IsPosPotBlock.lean#L14-L23

import Definitions.hex_f1.hex_23.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0
import Definitions.hex_0e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFubiniStudyPositive
import Definitions.hex_67.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicAtlasCoordCompatStatement
import Definitions.hex_53.hex_de.Def_Development_WeilBound_CoreStatements_CentralCharts_IsPosPotBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.PB
variable {n : ℕ} {K : Type} [Fintype K] [DecidableEq K] {J : K → Type} [∀ k, Fintype (J k)] {P : Ideal (MRing J)}

theorem AnalyticReference.An.fs_single_h (k₀ : K) (z : (Σ k, J k) → ℂ) :
    (fsHerm J (Pi.single k₀ 1)).h z = Real.sqrt (∑ i, ‖z ⟨k₀, i⟩‖ ^ 2) := by sorry
