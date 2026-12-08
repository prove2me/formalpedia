-- Prove2me | Theorems.hex_4c.hex_7e.Thm_GlobalTheory_T_goodRows_principalLevel_are_rows
-- name    : GlobalTheory.T.goodRows_principalLevel_are_rows
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:52:26.435616+00:00
-- url     : https://prove2.me/theorems/4c7e3a03-26c7-5379-8e67-d5ad278b092a
-- title:
--   T: good Rows principal Level are rows
-- statement:
--   The T construction uses the good Rows principal Level are rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GoodRowsPrincipalLevelAreRowsStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GoodRowsPrincipalLevelAreRowsStatement.lean#L11-L12

import Mathlib
import Definitions.hex_6c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodRowsPrincipalLevelAreRows
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_26.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodRowsPrincipalLevelAreRowsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.goodRows_principalLevel_are_rows : GoodRows := by sorry
