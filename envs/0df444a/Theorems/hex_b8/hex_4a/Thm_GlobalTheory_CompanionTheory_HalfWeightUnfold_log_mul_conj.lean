-- Prove2me | Theorems.hex_b8.hex_4a.Thm_GlobalTheory_CompanionTheory_HalfWeightUnfold_log_mul_conj
-- name    : GlobalTheory.CompanionTheory.HalfWeightUnfold.log_mul_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:19.141491+00:00
-- url     : https://prove2.me/theorems/b84a4923-a018-5035-acdb-075b807f22a7
-- title:
--   Half Weight Unfold: log mul conj
-- statement:
--   The Half Weight Unfold construction uses the log mul conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NeZeroOfRePos.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NeZeroOfRePos.lean#L22-L26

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

theorem GlobalTheory.CompanionTheory.HalfWeightUnfold.log_mul_conj {p : ℂ} (hp : 0 < p.re) : log (p * conj p) = log p + log (conj p) := by sorry
