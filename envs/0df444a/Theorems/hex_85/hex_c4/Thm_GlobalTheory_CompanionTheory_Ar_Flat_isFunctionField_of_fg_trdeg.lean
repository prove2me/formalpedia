-- Prove2me | Theorems.hex_85.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_isFunctionField_of_fg_trdeg
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.isFunctionField_of_fg_trdeg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:50:12.523983+00:00
-- url     : https://prove2.me/theorems/85c44ca4-e28e-5790-97f3-b2ae32cb699c
-- title:
--   Flat: is Function Field of fg trdeg
-- statement:
--   The Flat construction uses the is Function Field of fg trdeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsCurveOfFunctionField.lean#L11-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsCurveOfFunctionField.lean#L11-L51

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Definitions.hex_28.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsCurveOfFunctionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.FunctionField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.isFunctionField_of_fg_trdeg {k κ : Type} [Field k] [Field κ] [Algebra k κ]
    (hfg : (⊤ : IntermediateField k κ).FG) (htr : Algebra.trdeg k κ = 1) :
    IsFunctionField k κ := by sorry
