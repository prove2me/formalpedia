-- Prove2me | Theorems.hex_9d.hex_61.Thm_GlobalTheory_UniOff_intAt_add
-- name    : GlobalTheory.UniOff.intAt_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T07:15:10.801958+00:00
-- url     : https://prove2.me/theorems/9d61a186-9433-5518-b261-d413bf38fc64
-- title:
--   Uni Off: int At add
-- statement:
--   The Uni Off construction uses the int At add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GenericCharacterTrivialSuperdiagonalOffException.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GenericCharacterTrivialSuperdiagonalOffException.lean#L30-L32

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartTraceCharacterIdempotentInverseDiffere
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_90.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianPairingSelfDualCompletionIntegralAtPlacStatement
import Definitions.hex_84.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AuxiliaryWittIsotropicCoordinateEqPairingStatement
import Definitions.hex_cd.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitMemSpanStaircaseIdealProductsStatement
import Definitions.hex_44.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdeleIdempotentMulIntegralOfUnitFactorStatement
import Definitions.hex_be.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdeleIdempotentSmulMemLatticeCompletionAtPlaceStatement
import Definitions.hex_1a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenericCharacterTrivialSuperdiagonalOffException
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3d.hex_52.Thm_GlobalTheory_FinPlLoc_ePl_int
import Theorems.hex_62.hex_e1.Thm_GlobalTheory_FinPlLoc_idem_mem_intAt
import Theorems.hex_e4.hex_47.Thm_GlobalTheory_FinPl_LatMem_mem_idAt_iff
import Theorems.hex_57.hex_bb.Thm_GlobalTheory_LatPairInt_intAt_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.UniOff
open GlobalTheory.FinPlLoc (idem idem_mem_idAt idem_mem_intAt idem_mul_self cA_idem mem_idAt_iff ePl ePl_int evalV_ePl)

theorem GlobalTheory.UniOff.intAt_add {D : D7} {v : GlobalTheory.FinPl.Pl D} {z w : AE D} (h : z ∈ intAt D (· = v)) (h' : w ∈ intAt D (· = v)) :
    z + w ∈ intAt D (· = v) := by sorry
