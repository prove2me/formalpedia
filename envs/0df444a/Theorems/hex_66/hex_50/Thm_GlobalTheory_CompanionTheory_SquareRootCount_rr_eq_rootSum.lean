-- Prove2me | Theorems.hex_66.hex_50.Thm_GlobalTheory_CompanionTheory_SquareRootCount_rr_eq_rootSum
-- name    : GlobalTheory.CompanionTheory.SquareRootCount.rr_eq_rootSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:57.572002+00:00
-- url     : https://prove2.me/theorems/6650467e-4157-5c4b-aa07-bda5ac0df2db
-- title:
--   Square Root Count: rr eq root Sum
-- statement:
--   The Square Root Count construction uses the rr eq root Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountEqCardZmod.lean#L200-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountEqCardZmod.lean#L200-L209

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

theorem GlobalTheory.CompanionTheory.SquareRootCount.rr_eq_rootSum (n : ℤ) (d : ℕ) : Ad3.S.RR n d = rootSum n d := by sorry
