-- Prove2me | Theorems.hex_82.hex_16.Thm_GlobalTheory_CompanionTheory_SqrtCount_NN_zero_modulus
-- name    : GlobalTheory.CompanionTheory.SqrtCount.NN_zero_modulus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:57.506518+00:00
-- url     : https://prove2.me/theorems/8216cb04-db07-5b1e-9433-d70d23a01dfd
-- title:
--   Sqrt Count: NN zero modulus
-- statement:
--   The Sqrt Count construction uses the NN zero modulus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L337-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L337-L338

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

theorem GlobalTheory.CompanionTheory.SqrtCount.NN_zero_modulus (n : ℤ) : Ad3.S.NN n 0 = 0 := by sorry
