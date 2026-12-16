-- Prove2me | Theorems.hex_c6.hex_ea.Thm_GlobalTheory_LatJet_An_jetAnalytic_of_steps
-- name    : GlobalTheory.LatJet.An.jetAnalytic_of_steps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:45:44.362486+00:00
-- url     : https://prove2.me/theorems/c6ea18a5-8347-5271-b15d-8e9d3d45b276
-- title:
--   An: jet Analytic of steps
-- statement:
--   The An construction uses the jet Analytic of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnalyticAtOfDifferentiableOnFin.lean#L37-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnalyticAtOfDifferentiableOnFin.lean#L37-L101

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_25.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticAtOfDifferentiableOnFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatJet.An GlobalTheory.RealMult
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum iterD polydisc)
open scoped Classical Topology
open GlobalTheory GlobalTheory.LatJet GlobalTheory.LatJet.An

theorem GlobalTheory.LatJet.An.jetAnalytic_of_steps (hC : JetCalc) (hCh : JetChain) (hG : GermEx) (hK : CoordEx) (hZ : JetZeta) (hD : JetDet)
    (hS : GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates.Statement) : JetAnalytic := by sorry
