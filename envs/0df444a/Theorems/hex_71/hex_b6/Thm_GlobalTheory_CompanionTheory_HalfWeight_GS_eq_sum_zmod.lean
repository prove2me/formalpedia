-- Prove2me | Theorems.hex_71.hex_b6.Thm_GlobalTheory_CompanionTheory_HalfWeight_GS_eq_sum_zmod
-- name    : GlobalTheory.CompanionTheory.HalfWeight.GS_eq_sum_zmod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:42.916594+00:00
-- url     : https://prove2.me/theorems/71b61415-80c9-5f1b-95f9-69b76905f04a
-- title:
--   Half Weight: GS eq sum zmod
-- statement:
--   The Half Weight construction uses the GS eq sum zmod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaussSumConjugation.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaussSumConjugation.lean#L8-L23

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_ee.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaussSumConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeight

theorem GlobalTheory.CompanionTheory.HalfWeight.GS_eq_sum_zmod (d : ℕ) [NeZero d] (r : ℤ) :
    GS r d = ∑ y : ZMod d, ZMod.stdAddChar ((r : ZMod d) * y ^ 2) := by sorry
