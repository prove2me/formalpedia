-- Prove2me | Theorems.hex_c3.hex_3b.Thm_GlobalTheory_LatJet_An_jetAnalytic_of_periods
-- name    : GlobalTheory.LatJet.An.jetAnalytic_of_periods
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:49:11.483523+00:00
-- url     : https://prove2.me/theorems/c33b6f54-b884-5bd5-a0ea-a4b22b064ccb
-- title:
--   An: jet Analytic of periods
-- statement:
--   The An construction uses the jet Analytic of periods property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetAnalyticOfPeriods.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetAnalyticOfPeriods.lean#L24-L32

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_25.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticAtOfDifferentiableOnFin
import Definitions.hex_90.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivCompCongr
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOfPiNeZero
import Definitions.hex_92.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetCalculusStatementStatement
import Definitions.hex_50.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartOfHilbertBlumenthalStatement
import Definitions.hex_a0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordinateExistenceOfPeriodsStatement
import Definitions.hex_f9.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetDeterminantOfDeRhamStatement
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalFrameStatementStatement
import Definitions.hex_f4.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GermExistenceOfChartStatement
import Definitions.hex_a9.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetZetaOfDeRhamStatement
import Definitions.hex_6b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetAnalyticOfPeriods
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatJet.An
open GlobalTheory GlobalTheory.LatJet GlobalTheory.LatJet.An

theorem GlobalTheory.LatJet.An.jetAnalytic_of_periods :
    GlobalTheory.Published.GaussManinPeriods → GlobalTheory.Published.PeriodComparison → GlobalTheory.Published.HilbertBlumenthal →
      GlobalTheory.Published.GrothendieckDeformation → GlobalTheory.Published.AbelianDeRham → GlobalTheory.Published.AbelianDualCrystal →
      GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates.Statement → JetAnalytic := by sorry
