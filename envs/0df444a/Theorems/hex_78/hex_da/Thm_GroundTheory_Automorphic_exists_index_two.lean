-- Prove2me | Theorems.hex_78.hex_da.Thm_GroundTheory_Automorphic_exists_index_two
-- name    : GroundTheory.Automorphic.exists_index_two
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:50:58.602632+00:00
-- url     : https://prove2.me/theorems/78dada6d-7a69-5f08-b276-5f0ff818a141
-- title:
--   Automorphic: exists index two
-- statement:
--   The Automorphic construction uses the exists index two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalSplit.lean#L70-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalSplit.lean#L70-L82

import Mathlib
import Definitions.hex_49.hex_8c.Def_GroundTheory_AutomorphicForms_HermitianClassification
import Definitions.hex_4c.hex_9d.Def_GroundTheory_AutomorphicForms_HermitianNormLocal
import Definitions.hex_58.hex_df.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeAndRangePowLe
import Definitions.hex_25.hex_45.Def_GroundTheory_AutomorphicForms_HermitianLocalSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.LocalField ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

theorem GroundTheory.Automorphic.exists_index_two {s : F} (hs : ∀ r : F, r ^ 2 ≠ s) :
    ∃ N : Subgroup Fˣ, Nat.card (Fˣ ⧸ N) = 2 ∧ ∀ u : Fˣ, u ∈ N ↔ SqNorm s (u : F) := by sorry
