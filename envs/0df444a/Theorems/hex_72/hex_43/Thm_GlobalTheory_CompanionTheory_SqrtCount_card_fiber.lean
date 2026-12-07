-- Prove2me | Theorems.hex_72.hex_43.Thm_GlobalTheory_CompanionTheory_SqrtCount_card_fiber
-- name    : GlobalTheory.CompanionTheory.SqrtCount.card_fiber
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:30.67859+00:00
-- url     : https://prove2.me/theorems/7243af5c-c186-5a5e-b7d1-91ef4c0bb459
-- title:
--   Sqrt Count: card fiber
-- statement:
--   The Sqrt Count construction uses the card fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L28-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L28-L40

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

theorem GlobalTheory.CompanionTheory.SqrtCount.card_fiber {N d : ℕ} [NeZero N] [NeZero d] (hd : d ∣ N) (c : ZMod d) :
    (univ.filter (fun y : ZMod N => ZMod.castHom hd (ZMod d) y = c)).card * d = N := by sorry
