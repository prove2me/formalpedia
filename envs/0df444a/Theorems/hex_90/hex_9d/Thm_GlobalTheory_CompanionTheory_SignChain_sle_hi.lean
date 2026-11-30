-- Prove2me | Theorems.hex_90.hex_9d.Thm_GlobalTheory_CompanionTheory_SignChain_sle_hi
-- name    : GlobalTheory.CompanionTheory.SignChain.sle_hi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:19:38.717888+00:00
-- url     : https://prove2.me/theorems/909d8e7f-c6f7-5835-8cab-4236ac7255f7
-- title:
--   Sign Chain: sle hi
-- statement:
--   The Sign Chain construction uses the sle hi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightSupportBound.lean#L103-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightSupportBound.lean#L103-L111

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_fb.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightSupportBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SignChain
variable {m : ℕ}

theorem GlobalTheory.CompanionTheory.SignChain.sle_hi {S : Finset (Fin m → SignType)} (h : S.Nonempty)
    (hc : IsChain SLe (↑S : Set (Fin m → SignType))) {x} (hx : x ∈ S) : SLe x (hi S) := by sorry
