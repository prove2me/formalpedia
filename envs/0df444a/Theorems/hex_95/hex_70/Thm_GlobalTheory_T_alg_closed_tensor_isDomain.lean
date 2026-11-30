-- Prove2me | Theorems.hex_95.hex_70.Thm_GlobalTheory_T_alg_closed_tensor_isDomain
-- name    : GlobalTheory.T.alg_closed_tensor_isDomain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:11:23.372201+00:00
-- url     : https://prove2.me/theorems/95708064-1d5f-4ffd-b5d9-ced09fe6c1f6
-- title:
--   T: alg closed tensor is Domain
-- statement:
--   The T construction uses the alg closed tensor is Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AlgClosedTensorIsDomainStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AlgClosedTensorIsDomainStatement.lean#L5-L6

import Mathlib
import Definitions.hex_39.hex_54.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomain
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.alg_closed_tensor_isDomain : ∀ (K Ω C : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [Field C] [Algebra K C], (∀ a : Ω, IsAlgebraic K a → a ∈ (algebraMap K Ω).range) → IsDomain (Ω ⊗[K] C) := by sorry
