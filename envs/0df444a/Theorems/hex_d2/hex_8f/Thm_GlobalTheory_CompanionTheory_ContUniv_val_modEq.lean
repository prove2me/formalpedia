-- Prove2me | Theorems.hex_d2.hex_8f.Thm_GlobalTheory_CompanionTheory_ContUniv_val_modEq
-- name    : GlobalTheory.CompanionTheory.ContUniv.val_modEq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:11:08.214031+00:00
-- url     : https://prove2.me/theorems/d28fb583-2028-5263-acfd-b5ba01611243
-- title:
--   Cont Univ: val mod Eq
-- statement:
--   The Cont Univ construction uses the val mod Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentsCoarsenToLowerLevel.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentsCoarsenToLowerLevel.lean#L48-L53

import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLimHom
import Definitions.hex_0a.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsCoarsenToLowerLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContUniv

theorem GlobalTheory.CompanionTheory.ContUniv.val_modEq {N M : ℕ} [NeZero N] [NeZero M] (h : M ∣ N) (c : ZMod N) :
    c.val ≡ (ZMod.castHom h (ZMod M) c).val [MOD M] := by sorry
