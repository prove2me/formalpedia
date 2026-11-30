-- Prove2me | Theorems.hex_4d.hex_e6.Thm_GroundTheory_LocalField_natCard_tateNegOne_units
-- name    : GroundTheory.LocalField.natCard_tateNegOne_units
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T01:28:25.960389+00:00
-- url     : https://prove2.me/theorems/4de66193-ec46-418e-b055-62080a99f8c7
-- title:
--   Local Field: nat Card tate Neg One units
-- statement:
--   The Local Field construction uses the nat Card tate Neg One units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/HerbrandLocal.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/HerbrandLocal.lean#L65-L67

import Mathlib
import Definitions.hex_76.hex_72.Def_GroundTheory_LocalFields_HerbrandLocalBase
import Definitions.hex_00.hex_56.Def_GroundTheory_LocalFields_CompleteTrivialLocal
import Definitions.hex_a4.hex_eb.Def_GroundTheory_LocalFields_HerbrandLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open ValuativeRel GroundTheory.GroupCoh GroundTheory.Global
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L] {σ : L ≃ₐ[K] L}
variable [IsCyclic (L ≃ₐ[K] L)]
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L] [IsGalois K L]

theorem GroundTheory.LocalField.natCard_tateNegOne_units : Nat.card (TateNegOne (L ≃ₐ[K] L) Lˣ) = 1 := by sorry
