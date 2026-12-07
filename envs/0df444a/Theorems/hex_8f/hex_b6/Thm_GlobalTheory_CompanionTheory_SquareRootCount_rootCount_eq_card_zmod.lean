-- Prove2me | Theorems.hex_8f.hex_b6.Thm_GlobalTheory_CompanionTheory_SquareRootCount_rootCount_eq_card_zmod
-- name    : GlobalTheory.CompanionTheory.SquareRootCount.rootCount_eq_card_zmod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:47.383075+00:00
-- url     : https://prove2.me/theorems/8fb6872a-fb0f-5d4f-bbfc-232fad4aeda4
-- title:
--   Square Root Count: root Count eq card zmod
-- statement:
--   The Square Root Count construction uses the root Count eq card zmod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountEqCardZmod.lean#L178-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountEqCardZmod.lean#L178-L198

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_7a.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountEqCardZmod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SquareRootCount

theorem GlobalTheory.CompanionTheory.SquareRootCount.rootCount_eq_card_zmod (n : ℤ) (e : ℕ) [NeZero e] :
    rootCount n e = (univ.filter fun x : ZMod e => x ^ 2 = (n : ZMod e)).card := by sorry
