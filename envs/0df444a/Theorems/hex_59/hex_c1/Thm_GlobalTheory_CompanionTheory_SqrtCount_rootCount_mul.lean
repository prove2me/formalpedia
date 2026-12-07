-- Prove2me | Theorems.hex_59.hex_c1.Thm_GlobalTheory_CompanionTheory_SqrtCount_rootCount_mul
-- name    : GlobalTheory.CompanionTheory.SqrtCount.rootCount_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:02.359227+00:00
-- url     : https://prove2.me/theorems/59c18c82-eb13-5399-8390-2e381f9c22dd
-- title:
--   Sqrt Count: root Count mul
-- statement:
--   The Sqrt Count construction uses the root Count mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L15-L26

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_fe.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountOfNotDvdJacobi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SqrtCount

theorem GlobalTheory.CompanionTheory.SqrtCount.rootCount_mul (n : ℤ) {e e' : ℕ} (h : Nat.Coprime e e') :
    rootCount n (e * e') = rootCount n e * rootCount n e' := by sorry
