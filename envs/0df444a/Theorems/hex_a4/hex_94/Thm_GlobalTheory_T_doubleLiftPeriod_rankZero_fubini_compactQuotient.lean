-- Prove2me | Theorems.hex_a4.hex_94.Thm_GlobalTheory_T_doubleLiftPeriod_rankZero_fubini_compactQuotient
-- name    : GlobalTheory.T.doubleLiftPeriod_rankZero_fubini_compactQuotient
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:35:28.89941+00:00
-- url     : https://prove2.me/theorems/a494a038-8108-5e0a-8e95-a489ee8c7b10
-- title:
--   T: double Lift Period rank Zero fubini compact Quotient
-- statement:
--   The T construction uses the double Lift Period rank Zero fubini compact Quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubleLiftPeriodRankZeroFubiniCompactQuotientStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubleLiftPeriodRankZeroFubiniCompactQuotientStatement.lean#L13-L14

import Mathlib
import Definitions.hex_e2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleLiftPeriodRankZeroFubiniCompactQuotient
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_f9.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleLiftPeriodRankZeroFubiniCompactQuotientStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.doubleLiftPeriod_rankZero_fubini_compactQuotient : ∀ D : D7, LastLaw D := by sorry
