-- Prove2me | Theorems.hex_c4.hex_01.Thm_P2M_GlobalTheory_AdjScalar_cA_incA__06207e12300d
-- name    : P2M_GlobalTheory_AdjScalar_cA_incA__06207e12300d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:55:33.300841+00:00
-- url     : https://prove2.me/theorems/c401a6c3-5166-5b58-85a4-1be52c28d728
-- title:
--   P2 M Global Theory Adj Scalar c A inc A  06207e12300d: P2 M Global Theory Adj Scalar c A inc A  06207e12300d
-- statement:
--   The P2 M Global Theory Adj Scalar c A inc A  06207e12300d construction uses the P2 M Global Theory Adj Scalar c A inc A  06207e12300d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IdeleFrameAdjointMatrixHalfIdempotentSmul.lean#L38-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IdeleFrameAdjointMatrixHalfIdempotentSmul.lean#L38-L38

import Mathlib
import Definitions.hex_5c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RedMFrMapAdjZero
import Definitions.hex_16.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdeleFrameAdjointMatrixHalfIdempotentSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LiftLevel
noncomputable section
open GlobalTheory GlobalTheory.AdjScalar
variable {D : D7}

theorem P2M_GlobalTheory_AdjScalar_cA_incA__06207e12300d (c : D.host.E) : cA D (incA D c) = incA D (star c) := by sorry

alias «GlobalTheory».«AdjScalar».«cA_incA'» := P2M_GlobalTheory_AdjScalar_cA_incA__06207e12300d
