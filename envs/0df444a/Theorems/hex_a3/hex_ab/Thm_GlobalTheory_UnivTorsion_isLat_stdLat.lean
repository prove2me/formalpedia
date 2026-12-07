-- Prove2me | Theorems.hex_a3.hex_ab.Thm_GlobalTheory_UnivTorsion_isLat_stdLat
-- name    : GlobalTheory.UnivTorsion.isLat_stdLat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:29:44.247194+00:00
-- url     : https://prove2.me/theorems/a3ab77ed-ac5e-55ca-b5da-23b98f2f400a
-- title:
--   Univ Torsion: is Lat std Lat
-- statement:
--   The Univ Torsion construction uses the is Lat std Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversalTorsionHermitianFunction.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversalTorsionHermitianFunction.lean#L30-L32

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_17.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricChernFlat
import Definitions.hex_91.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnected
import Definitions.hex_3c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapRigidity
import Definitions.hex_b6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlat
import Definitions.hex_ca.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalTorsionHermitianFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
open GlobalTheory.TorsionForm (IsDatum IsTorsionForm Ext)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (riem transl translPullFactor IsFactor thetaExp IsLat IsPeriodMap)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnivTorsion

theorem GlobalTheory.UnivTorsion.isLat_stdLat (g : ℕ) : IsLat (stdLat g) := by sorry
