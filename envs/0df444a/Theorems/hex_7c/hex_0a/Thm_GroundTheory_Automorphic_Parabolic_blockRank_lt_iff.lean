-- Prove2me | Theorems.hex_7c.hex_0a.Thm_GroundTheory_Automorphic_Parabolic_blockRank_lt_iff
-- name    : GroundTheory.Automorphic.Parabolic.blockRank_lt_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:14:49.791189+00:00
-- url     : https://prove2.me/theorems/7c0ad025-1211-5ae7-9525-323b75736e13
-- title:
--   Parabolic: block Rank lt iff
-- statement:
--   The Parabolic construction uses the block Rank lt iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthJacquet.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthJacquet.lean#L56-L61

import Mathlib
import Definitions.hex_47.hex_e2.Def_GroundTheory_AutomorphicForms_FiniteLengthSubquotient
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Function
open GroundTheory.Automorphic.Parabolic
open Function Matrix Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {α α' : Type*} [LinearOrder α] [LinearOrder α'] {β : Fin n → α} {γ : Fin n → α'}
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GroundTheory.Automorphic.Parabolic.blockRank_lt_iff {i j : Fin n} : blockRank β i < blockRank β j ↔ β i < β j := by sorry
