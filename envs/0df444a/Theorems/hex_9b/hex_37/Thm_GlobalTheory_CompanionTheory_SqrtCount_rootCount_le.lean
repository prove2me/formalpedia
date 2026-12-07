-- Prove2me | Theorems.hex_9b.hex_37.Thm_GlobalTheory_CompanionTheory_SqrtCount_rootCount_le
-- name    : GlobalTheory.CompanionTheory.SqrtCount.rootCount_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:01.556976+00:00
-- url     : https://prove2.me/theorems/9b377311-f4c7-5db3-b713-9245829bf174
-- title:
--   Sqrt Count: root Count le
-- statement:
--   The Sqrt Count construction uses the root Count le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L162-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L162-L174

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

theorem GlobalTheory.CompanionTheory.SqrtCount.rootCount_le {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) (n : ℤ) (v j : ℕ)
    (hv : ¬ (p : ℤ) ^ (v + 1) ∣ n) : rootCount n (p ^ j) ≤ 2 * p ^ v := by sorry
