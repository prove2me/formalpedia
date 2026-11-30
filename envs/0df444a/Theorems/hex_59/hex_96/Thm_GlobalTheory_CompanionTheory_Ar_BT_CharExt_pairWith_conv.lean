-- Prove2me | Theorems.hex_59.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharExt_pairWith_conv
-- name    : GlobalTheory.CompanionTheory.Ar.BT.CharExt.pairWith_conv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:31:04.450476+00:00
-- url     : https://prove2.me/theorems/59964748-3e7f-438b-9c8a-780d1c1e91d4
-- title:
--   Char Ext: pair With conv
-- statement:
--   The Char Ext construction uses the pair With conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderContainsCharacters.lean#L118-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderContainsCharacters.lean#L118-L123

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.CharExt
variable {R : Type} [CommRing R] {T : Type} [CommGroup T] [Fintype T]
variable (K : Type) [Field K] [Algebra R K]
variable {K}

theorem GlobalTheory.CompanionTheory.Ar.BT.CharExt.pairWith_conv {c : T → K} (hc : ∀ x y, c (x * y) = c x * c y) (l m : T → K) :
    pairWith (R := R) c (conv l m) = pairWith (R := R) c l * pairWith (R := R) c m := by sorry
