-- Prove2me | Theorems.hex_ad.hex_cc.Thm_GlobalTheory_CompanionTheory_TorusCh_Signs_eq_neg_one_of
-- name    : GlobalTheory.CompanionTheory.TorusCh.Signs.eq_neg_one_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:02:44.231495+00:00
-- url     : https://prove2.me/theorems/adccf548-44de-5619-9328-a101ab5c0a05
-- title:
--   Signs: eq neg one of
-- statement:
--   The Signs construction uses the eq neg one of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLatticeDecomposition.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLatticeDecomposition.lean#L39-L41

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_fb.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLatticeDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh GlobalTheory.CompanionTheory.TorusCh.Signs

theorem GlobalTheory.CompanionTheory.TorusCh.Signs.eq_neg_one_of {x : SignType} : x ≠ 0 → x ≠ 1 → x = -1 := by sorry
