-- Prove2me | Theorems.hex_d1.hex_92.Thm_GlobalTheory_UnivTorsion_univTorsion_hermFun
-- name    : GlobalTheory.UnivTorsion.univTorsion_hermFun
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:28:57.507102+00:00
-- url     : https://prove2.me/theorems/d1923d16-cb81-58a9-8bb5-96f1cf96eda8
-- title:
--   Univ Torsion: univ Torsion herm Fun
-- statement:
--   The Univ Torsion construction uses the univ Torsion herm Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversalTorsionHermitianFunction.lean#L71-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversalTorsionHermitianFunction.lean#L71-L155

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

theorem GlobalTheory.UnivTorsion.univTorsion_hermFun : GlobalTheory.Published.BismutKoehlerTorsion → Naturality → ∀ g : ℕ,
    ∃ F : symMat g → symMat g → Ext (1 + 1), IsHermFun g F ∧ ∀ s ∈ siegel g, ∀ (v : symMat g)
      (T : Ext (1 + 1)), IsUnivTorsion g s v T ↔ T = F s v := by sorry
