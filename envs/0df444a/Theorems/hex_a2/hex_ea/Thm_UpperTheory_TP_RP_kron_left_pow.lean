-- Prove2me | Theorems.hex_a2.hex_ea.Thm_UpperTheory_TP_RP_kron_left_pow
-- name    : UpperTheory.TP.RP.kron_left_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:10:12.51206+00:00
-- url     : https://prove2.me/theorems/a2ea06b7-7bee-5b26-aba3-3b77ce0dfe65
-- title:
--   RP: kron left pow
-- statement:
--   The RP construction uses the kron left pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L278-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L278-L282

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b4.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_LinDer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.RealLift
open UpperTheory UpperTheory.TP UpperTheory.TP.RP
open scoped Kronecker
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem UpperTheory.TP.RP.kron_left_pow (Y : Matrix α α ℂ) (n : ℕ) :
    (Y ⊗ₖ (1 : Matrix β β ℂ)) ^ n = (Y ^ n) ⊗ₖ (1 : Matrix β β ℂ) := by sorry
