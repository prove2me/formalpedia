-- Prove2me | Theorems.hex_4a.hex_38.Thm_GlobalTheory_CompanionTheory_SqrtCount_card_fiber_pow
-- name    : GlobalTheory.CompanionTheory.SqrtCount.card_fiber_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:31.927147+00:00
-- url     : https://prove2.me/theorems/4a383719-eb8f-5105-a89f-354be30ae5b2
-- title:
--   Sqrt Count: card fiber pow
-- statement:
--   The Sqrt Count construction uses the card fiber pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L96-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L96-L102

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

theorem GlobalTheory.CompanionTheory.SqrtCount.card_fiber_pow {p : ℕ} [NeZero p] {j k : ℕ} (hk : k ≤ j) (c : ZMod (p ^ k)) :
    (univ.filter (fun y : ZMod (p ^ j) =>
      ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)) y = c)).card = p ^ (j - k) := by sorry
