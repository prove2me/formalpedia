-- Prove2me | Theorems.hex_67.hex_1b.Thm_GlobalTheory_CompanionTheory_SqrtCount_NN_eq_rootCount
-- name    : GlobalTheory.CompanionTheory.SqrtCount.NN_eq_rootCount
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:57.63862+00:00
-- url     : https://prove2.me/theorems/671b2ea0-e5dc-5e68-836b-418a6e61dcdf
-- title:
--   Sqrt Count: NN eq root Count
-- statement:
--   The Sqrt Count construction uses the NN eq root Count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L317-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L317-L335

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

theorem GlobalTheory.CompanionTheory.SqrtCount.NN_eq_rootCount (n : ℤ) (e : ℕ) [NeZero e] : Ad3.S.NN n e = rootCount n e := by sorry
