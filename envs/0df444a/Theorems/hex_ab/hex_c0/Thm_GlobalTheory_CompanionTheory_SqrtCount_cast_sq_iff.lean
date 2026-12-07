-- Prove2me | Theorems.hex_ab.hex_c0.Thm_GlobalTheory_CompanionTheory_SqrtCount_cast_sq_iff
-- name    : GlobalTheory.CompanionTheory.SqrtCount.cast_sq_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:53.575908+00:00
-- url     : https://prove2.me/theorems/abc07c71-d072-5ce7-ba66-05f1f0574fa0
-- title:
--   Sqrt Count: cast sq iff
-- statement:
--   The Sqrt Count construction uses the cast sq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L92-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L92-L94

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

theorem GlobalTheory.CompanionTheory.SqrtCount.cast_sq_iff (N : ℕ) (a n : ℤ) :
    (a : ZMod N) ^ 2 = (n : ZMod N) ↔ (N : ℤ) ∣ a ^ 2 - n := by sorry
