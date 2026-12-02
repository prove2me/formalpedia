-- Prove2me | Theorems.hex_8f.hex_4e.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodOfRiem_herm_change
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.PeriodOfRiem.herm_change
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T17:28:21.168426+00:00
-- url     : https://prove2.me/theorems/8f4eb324-890a-57e1-b07a-3fe7d7c9a42e
-- title:
--   Period Of Riem: herm change
-- statement:
--   The Period Of Riem construction uses the herm change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalHolomorphicPeriodFamily.lean#L80-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalHolomorphicPeriodFamily.lean#L80-L87

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_0e.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicPeriodFamily
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PeriodOfRiem
variable {g : ℕ} {Λ : Type} [AddCommGroup Λ]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.PeriodOfRiem.herm_change (Hm W : Matrix (Fin g) (Fin g) ℂ) (y y' : Fin g → ℂ) :
    hermForm (Wᵀ * Hm * W.map star) y y' = hermForm Hm (W *ᵥ y) (W *ᵥ y') := by sorry
