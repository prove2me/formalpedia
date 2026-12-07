-- Prove2me | Theorems.hex_7b.hex_03.Thm_GlobalTheory_CompanionTheory_HalfWeightUnfold_pair
-- name    : GlobalTheory.CompanionTheory.HalfWeightUnfold.pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:56.403873+00:00
-- url     : https://prove2.me/theorems/7b035732-3bf7-58c9-acc6-04ce220b6600
-- title:
--   Half Weight Unfold: pair
-- statement:
--   The Half Weight Unfold construction uses the pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NeZeroOfRePos.lean#L28-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NeZeroOfRePos.lean#L28-L39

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

theorem GlobalTheory.CompanionTheory.HalfWeightUnfold.pair {p : ℂ} (hp : 0 < p.re) (k ν : ℕ) (ω α β : ℂ) (h1 : (k : ℂ) - ω = -α)
    (h2 : (ν : ℂ) + 1 / 2 - ω = -β) :
    p ^ k * ((conj p) ^ ν * (conj p) ^ (1 / 2 : ℂ)) * (p * conj p) ^ (-ω) =
      p ^ (-α) * (conj p) ^ (-β) := by sorry
