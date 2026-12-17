-- Prove2me | Theorems.hex_a4.hex_1d.Thm_GlobalTheory_T_periods_span_deRhamHomology_rank_two_g
-- name    : GlobalTheory.T.periods_span_deRhamHomology_rank_two_g
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:31:19.317498+00:00
-- url     : https://prove2.me/theorems/a41d8e0d-782e-5cb3-8c1a-1964d17dc355
-- title:
--   T: periods span de Rham Homology rank two g
-- statement:
--   The T construction uses the periods span de Rham Homology rank two g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodsSpanDeRhamHomologyRankTwoGStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodsSpanDeRhamHomologyRankTwoGStatement.lean#L11-L12

import Mathlib
import Definitions.hex_70.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsSpanDeRhamHomologyRankTwoG
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_43.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsSpanDeRhamHomologyRankTwoGStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer GlobalTheory.AnPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.periods_span_deRhamHomology_rank_two_g : PSpan := by sorry
