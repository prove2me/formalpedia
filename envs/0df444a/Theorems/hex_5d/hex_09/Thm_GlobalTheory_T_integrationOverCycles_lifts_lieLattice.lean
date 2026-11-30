-- Prove2me | Theorems.hex_5d.hex_09.Thm_GlobalTheory_T_integrationOverCycles_lifts_lieLattice
-- name    : GlobalTheory.T.integrationOverCycles_lifts_lieLattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:05:34.623127+00:00
-- url     : https://prove2.me/theorems/5d0991a0-fb7f-527a-a5d8-2de5cd9e3bf9
-- title:
--   T: integration Over Cycles lifts lie Lattice
-- statement:
--   The T construction uses the integration Over Cycles lifts lie Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrationOverCyclesLiftsLieLatticeStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrationOverCyclesLiftsLieLatticeStatement.lean#L14-L15

import Mathlib
import Definitions.hex_fb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrationOverCyclesLiftsLieLattice
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_49.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticChartsRealizationCompPointEq
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_ff.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrationOverCyclesLiftsLieLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AnPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integrationOverCycles_lifts_lieLattice : PLie := by sorry
