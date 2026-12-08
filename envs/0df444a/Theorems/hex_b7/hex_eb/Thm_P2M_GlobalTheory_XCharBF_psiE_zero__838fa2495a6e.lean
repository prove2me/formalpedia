-- Prove2me | Theorems.hex_b7.hex_eb.Thm_P2M_GlobalTheory_XCharBF_psiE_zero__838fa2495a6e
-- name    : P2M_GlobalTheory_XCharBF_psiE_zero__838fa2495a6e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T07:16:18.947347+00:00
-- url     : https://prove2.me/theorems/b7eb4349-1a1c-5adf-aea8-00c63fda03d3
-- title:
--   P2 M Global Theory XChar BF psi E zero  838fa2495a6e: P2 M Global Theory XChar BF psi E zero  838fa2495a6e
-- statement:
--   The P2 M Global Theory XChar BF psi E zero  838fa2495a6e construction uses the P2 M Global Theory XChar BF psi E zero  838fa2495a6e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicTraceCharDifferentGenConjIdealCompletionAl.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicTraceCharDifferentGenConjIdealCompletionAl.lean#L41-L43

import Mathlib
import Definitions.hex_d5.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TmulMemComplId
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartTraceCharacterIdempotentInverseDiffere
import Definitions.hex_62.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicTraceCharDifferentGenConjIdealCompletionAl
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
noncomputable section
open GlobalTheory GlobalTheory.XCharBF
variable {D : D7}

theorem P2M_GlobalTheory_XCharBF_psiE_zero__838fa2495a6e (ψ : AddChar (AF D.host.F) ℂ) : psiE ψ (0 : AE D) = 1 := by sorry

alias «GlobalTheory».«XCharBF».«psiE_zero'» := P2M_GlobalTheory_XCharBF_psiE_zero__838fa2495a6e
