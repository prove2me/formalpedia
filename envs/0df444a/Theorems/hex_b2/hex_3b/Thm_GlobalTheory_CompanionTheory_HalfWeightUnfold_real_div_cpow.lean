-- Prove2me | Theorems.hex_b2.hex_3b.Thm_GlobalTheory_CompanionTheory_HalfWeightUnfold_real_div_cpow
-- name    : GlobalTheory.CompanionTheory.HalfWeightUnfold.real_div_cpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:14.5665+00:00
-- url     : https://prove2.me/theorems/b23b14f8-322f-51a7-b2be-da37765151f0
-- title:
--   Half Weight Unfold: real div cpow
-- statement:
--   The Half Weight Unfold construction uses the real div cpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NeZeroOfRePos.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NeZeroOfRePos.lean#L49-L53

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_04.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NeZeroOfRePos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open Complex CongruenceSubgroup
open scoped MatrixGroups ModularForm ComplexConjugate Real
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeightUnfold

theorem GlobalTheory.CompanionTheory.HalfWeightUnfold.real_div_cpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℂ) :
    (((a / b : ℝ)) : ℂ) ^ x = (a : ℂ) ^ x * (b : ℂ) ^ (-x) := by sorry
