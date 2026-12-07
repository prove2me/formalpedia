-- Prove2me | Theorems.hex_4d.hex_ce.Thm_GlobalTheory_CompanionTheory_SquareRootCount_addCharAt_mul
-- name    : GlobalTheory.CompanionTheory.SquareRootCount.addCharAt_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:00:06.401479+00:00
-- url     : https://prove2.me/theorems/4dcec71e-d057-53f5-add0-c01080d0f049
-- title:
--   Square Root Count: add Char At mul
-- statement:
--   The Square Root Count construction uses the add Char At mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountEqCardZmod.lean#L126-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountEqCardZmod.lean#L126-L133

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

theorem GlobalTheory.CompanionTheory.SquareRootCount.addCharAt_mul {g e : ℕ} (hg : 0 < g) (he : 0 < e) (t : ℤ) :
    addCharAt (g * e) ((g : ℤ) * t) = addCharAt e t := by sorry
