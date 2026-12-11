-- Prove2me | Theorems.hex_9a.hex_73.Thm_GlobalTheory_StairCols_incA_mul_tmul
-- name    : GlobalTheory.StairCols.incA_mul_tmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-11T05:41:28.535396+00:00
-- url     : https://prove2.me/theorems/9a7373c6-d04f-509c-9f54-1273ecd7f6fa
-- title:
--   Stair Cols: inc A mul tmul
-- statement:
--   The Stair Cols construction uses the inc A mul tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeColumnsOffFiniteSet.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeColumnsOffFiniteSet.lean#L95-L99

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartTraceCharacterIdempotentInverseDiffere
import Definitions.hex_72.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HkSplit
import Definitions.hex_d6.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeColumnsOffFiniteSet
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c2.hex_aa.Thm_GlobalTheory_SeeSaw_idV_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory.FinPl (latMul colMul)
open GlobalTheory.SeeSaw (idV idV_mono)
open GlobalTheory GlobalTheory.StairCols
variable {D : D7}

theorem GlobalTheory.StairCols.incA_mul_tmul (e : D.host.E) (x : AF D.host.F) (b : D.host.E) :
    incA D e * (x ⊗ₜ[D.host.F] b) = x ⊗ₜ[D.host.F] (e * b) := by sorry
