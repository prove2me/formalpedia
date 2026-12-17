-- Prove2me | Theorems.hex_49.hex_9f.Thm_PositivityTheory_HtPt_Qac_isIntegral_of_forall_mem
-- name    : PositivityTheory.HtPt.Qac.isIntegral_of_forall_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:00:28.935117+00:00
-- url     : https://prove2.me/theorems/499fde0c-b76e-542c-b6de-292f1e85e9d2
-- title:
--   Qac: is Integral of forall mem
-- statement:
--   The Qac construction uses the is Integral of forall mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/QacInt.lean#L117-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/QacInt.lean#L117-L124

import Mathlib
import Definitions.hex_1d.hex_f5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyBadSt
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LeWchartOne
import Definitions.hex_c8.hex_ff.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_LieMultComp
import Definitions.hex_9b.hex_55.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_QacInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Qac

theorem PositivityTheory.HtPt.Qac.isIntegral_of_forall_mem {L : Type} [Field L] [NumberField L] (a : L)
    (h : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
      a ∈ Localization.subalgebra.ofField L _ v.asIdeal.primeCompl_le_nonZeroDivisors) : IsIntegral ℤ a := by sorry
