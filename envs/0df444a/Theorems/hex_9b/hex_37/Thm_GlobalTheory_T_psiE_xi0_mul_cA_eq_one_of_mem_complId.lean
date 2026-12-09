-- Prove2me | Theorems.hex_9b.hex_37.Thm_GlobalTheory_T_psiE_xi0_mul_cA_eq_one_of_mem_complId
-- name    : GlobalTheory.T.psiE_xi0_mul_cA_eq_one_of_mem_complId
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:52:45.337237+00:00
-- url     : https://prove2.me/theorems/9b376e16-87a8-58d5-a09e-1654afe11fc8
-- title:
--   T: psi E xi0 mul c A eq one of mem compl Id
-- statement:
--   The T construction uses the psi E xi0 mul c A eq one of mem compl Id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicTraceCharDifferentGenConjIdealCompletionAlStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicTraceCharDifferentGenConjIdealCompletionAlStatement.lean#L14-L15

import Mathlib
import Definitions.hex_62.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicTraceCharDifferentGenConjIdealCompletionAl
import Mathlib
import Definitions.hex_d5.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TmulMemComplId
import Definitions.hex_87.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicTraceCharDifferentGenConjIdealCompletionAlStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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
open GlobalTheory.XCharBF
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.psiE_xi0_mul_cA_eq_one_of_mem_complId : ∀ {D : D7} {ψ : AddChar (AF D.host.F) ℂ}, IsStdChar D ψ (-1) → ∀ s ∈ complId (D.host.AA * D.host.AAbar), psiE ψ (incA D D.host.xi0 * cA D s) = 1 := by sorry
