-- Prove2me | Theorems.hex_a0.hex_9a.Thm_GlobalTheory_CompanionTheory_HalfWeightUnfold_arg_ne_pi
-- name    : GlobalTheory.CompanionTheory.HalfWeightUnfold.arg_ne_pi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:49.600586+00:00
-- url     : https://prove2.me/theorems/a09a7476-1426-5344-9191-4ab488e51883
-- title:
--   Half Weight Unfold: arg ne pi
-- statement:
--   The Half Weight Unfold construction uses the arg ne pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NeZeroOfRePos.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NeZeroOfRePos.lean#L13-L16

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

theorem GlobalTheory.CompanionTheory.HalfWeightUnfold.arg_ne_pi {p : ℂ} (hp : 0 < p.re) : p.arg ≠ π := by sorry
