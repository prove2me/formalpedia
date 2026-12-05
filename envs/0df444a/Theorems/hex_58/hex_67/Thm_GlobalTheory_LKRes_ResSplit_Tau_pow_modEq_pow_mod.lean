-- Prove2me | Theorems.hex_58.hex_67.Thm_GlobalTheory_LKRes_ResSplit_Tau_pow_modEq_pow_mod
-- name    : GlobalTheory.LKRes.ResSplit.Tau.pow_modEq_pow_mod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:50:53.261198+00:00
-- url     : https://prove2.me/theorems/58670c9f-19a1-5345-9281-a6ec50a73fe3
-- title:
--   Tau: pow mod Eq pow mod
-- statement:
--   The Tau construction uses the pow mod Eq pow mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrobeniusAutomorphismGcd.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrobeniusAutomorphismGcd.lean#L16-L20

import Mathlib
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
import Definitions.hex_c8.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusAutomorphismGcd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit GlobalTheory.LKRes.ResSplit.Tau

theorem GlobalTheory.LKRes.ResSplit.Tau.pow_modEq_pow_mod (p r a : ℕ) (hp : 1 ≤ p) : p ^ a ≡ p ^ (a % r) [MOD p ^ r - 1] := by sorry
