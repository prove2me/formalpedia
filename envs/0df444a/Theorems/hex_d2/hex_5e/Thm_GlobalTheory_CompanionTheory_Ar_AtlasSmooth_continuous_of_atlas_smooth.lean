-- Prove2me | Theorems.hex_d2.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_AtlasSmooth_continuous_of_atlas_smooth
-- name    : GlobalTheory.CompanionTheory.Ar.AtlasSmooth.continuous_of_atlas_smooth
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:59:41.778321+00:00
-- url     : https://prove2.me/theorems/d25e6689-6e47-5430-a1d6-ecab51e8e590
-- title:
--   Atlas Smooth: continuous of atlas smooth
-- statement:
--   The Atlas Smooth construction uses the continuous of atlas smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SmoothOnAtlasContinuous.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SmoothOnAtlasContinuous.lean#L12-L15

import Mathlib
import Definitions.hex_45.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PositionPot
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_d7.hex_27.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_StokesA
import Definitions.hex_b5.hex_52.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothOnAtlasContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AtlasSmooth

theorem GlobalTheory.CompanionTheory.Ar.AtlasSmooth.continuous_of_atlas_smooth :
    ∀ (e : ℕ) (X : Type) [TopologicalSpace X] (A : ReciprocityTheory.AnForm.M.FinHolAtlas e X) (f : X → ℝ),
      A.Smooth f → Continuous f := by sorry
