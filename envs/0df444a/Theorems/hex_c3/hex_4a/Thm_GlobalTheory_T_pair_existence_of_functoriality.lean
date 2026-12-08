-- Prove2me | Theorems.hex_c3.hex_4a.Thm_GlobalTheory_T_pair_existence_of_functoriality
-- name    : GlobalTheory.T.pair_existence_of_functoriality
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:45:12.25858+00:00
-- url     : https://prove2.me/theorems/c34ab83e-d05c-5298-acd6-315fa08b226c
-- title:
--   T: pair existence of functoriality
-- statement:
--   The T construction uses the pair existence of functoriality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PairExistenceOfFunctorialityStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PairExistenceOfFunctorialityStatement.lean#L11-L12

import Mathlib
import Definitions.hex_61.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairExistenceOfFunctoriality
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_48.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairExistenceOfFunctorialityStatement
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

theorem GlobalTheory.T.pair_existence_of_functoriality : GlobalTheory.FunPr.Hypotheses₂ → PairEx := by sorry
