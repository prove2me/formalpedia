-- Prove2me | Theorems.hex_96.hex_d4.Thm_GlobalTheory_UnivTorsion_isDatum_theta
-- name    : GlobalTheory.UnivTorsion.isDatum_theta
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:29:13.540392+00:00
-- url     : https://prove2.me/theorems/96d45271-a608-5a05-a1e7-95965ed197eb
-- title:
--   Univ Torsion: is Datum theta
-- statement:
--   The Univ Torsion construction uses the is Datum theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversalTorsionHermitianFunction.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversalTorsionHermitianFunction.lean#L45-L49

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

theorem GlobalTheory.UnivTorsion.isDatum_theta (g : ℕ) :
    IsDatum (siegel g) tauU (stdLat g) (thJ g) (thH g) ∧ ChernIsFlat (siegel g) tauU (thH g) := by sorry
