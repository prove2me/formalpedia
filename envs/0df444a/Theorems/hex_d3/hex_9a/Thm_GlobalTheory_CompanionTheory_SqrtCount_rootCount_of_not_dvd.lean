-- Prove2me | Theorems.hex_d3.hex_9a.Thm_GlobalTheory_CompanionTheory_SqrtCount_rootCount_of_not_dvd
-- name    : GlobalTheory.CompanionTheory.SqrtCount.rootCount_of_not_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:03.522764+00:00
-- url     : https://prove2.me/theorems/d39ae7e4-6082-5941-b00e-243ca9938e49
-- title:
--   Sqrt Count: root Count of not dvd
-- statement:
--   The Sqrt Count construction uses the root Count of not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L250-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L250-L304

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

theorem GlobalTheory.CompanionTheory.SqrtCount.rootCount_of_not_dvd {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) (j : ℕ) :
    (rootCount n (p ^ (j + 1)) : ℤ) = 1 + legendreSym p n := by sorry
