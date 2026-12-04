-- Prove2me | Theorems.hex_51.hex_1b.Thm_GlobalTheory_OriginBoxVac_basePt_zero_of_var
-- name    : GlobalTheory.OriginBoxVac.basePt_zero_of_var
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:04:00.586134+00:00
-- url     : https://prove2.me/theorems/511b3148-beb4-5149-b1cf-fadb8bc8c930
-- title:
--   Origin Box Vac: base Pt zero of var
-- statement:
--   The Origin Box Vac construction uses the base Pt zero of var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndicatorMoveArgsOriginEqBoxIndicator.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndicatorMoveArgsOriginEqBoxIndicator.lean#L32-L35

import Mathlib
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorUniformizerExponent
import Definitions.hex_f7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorMoveArgsOriginEqBoxIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open GlobalTheory.OriginBox GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
noncomputable section
open GlobalTheory GlobalTheory.OriginBoxVac

theorem GlobalTheory.OriginBoxVac.basePt_zero_of_var {k : Type} [Field k] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {c : ℕ} (r : n ⊕ Fin c) (s : n' ⊕ Fin (c + 1)) (h : Free (c / 2 + 1) (r, s) ∨ Kept (r, s)) :
    basePt c (0 : Matrix n n' k) r s = 0 := by sorry
