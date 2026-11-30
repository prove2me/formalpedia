-- Prove2me | Theorems.hex_9e.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharExt_isIntegral_pairWith
-- name    : GlobalTheory.CompanionTheory.Ar.BT.CharExt.isIntegral_pairWith
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:30:52.24131+00:00
-- url     : https://prove2.me/theorems/9ec257e6-821e-4dd7-826f-a676fcc1e9c7
-- title:
--   Char Ext: is Integral pair With
-- statement:
--   The Char Ext construction uses the is Integral pair With property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderContainsCharacters.lean#L125-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderContainsCharacters.lean#L125-L146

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

theorem GlobalTheory.CompanionTheory.Ar.BT.CharExt.isIntegral_pairWith [FaithfulSMul R K] {A : Subalgebra R (T → R)} (hA : IsHopfOrder A)
    {c : T → K} (hc : ∀ x y, c (x * y) = c x * c y) (hc1 : c 1 = 1)
    {l : T → K} (hl : l ∈ dualOrder K A) : IsIntegral R (pairWith (R := R) c l) := by sorry
