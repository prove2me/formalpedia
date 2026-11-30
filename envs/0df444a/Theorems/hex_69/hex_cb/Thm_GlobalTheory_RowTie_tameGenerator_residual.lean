-- Prove2me | Theorems.hex_69.hex_cb.Thm_GlobalTheory_RowTie_tameGenerator_residual
-- name    : GlobalTheory.RowTie.tameGenerator_residual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:32:06.730383+00:00
-- url     : https://prove2.me/theorems/69cb2476-46ac-5b36-bdf4-1ca2d8faf899
-- title:
--   Row Tie: tame Generator residual
-- statement:
--   The Row Tie construction uses the tame Generator residual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameGeneratorResidual.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameGeneratorResidual.lean#L11-L20

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_04.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyReductionGoodPrimeStatement
import Definitions.hex_83.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReductionTrivialOnWildInertiaStatement
import Definitions.hex_c9.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFrobeniusConjInertiaPowModWildStatement
import Definitions.hex_bb.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameGeneratorResidual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.RowTie

theorem GlobalTheory.RowTie.tameGenerator_residual (D : D7) (h1 : GlobalTheory.RowCopy.RbarTie D) (h2 : GlobalTheory.RowTie.IotaRed D)
    (h3 : GlobalTheory.RowTie.LabTame D.nd D.naut) (h4 : GlobalTheory.RowTie.RowRepAtG D) :
    GlobalTheory.RowCopy.JointOccurrenceCondition D := by sorry
