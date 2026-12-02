-- Prove2me | Theorems.hex_54.hex_f3.Thm_GroundTheory_Automorphic_le_of_le_of_natCard_eq_two
-- name    : GroundTheory.Automorphic.le_of_le_of_natCard_eq_two
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:50:47.806241+00:00
-- url     : https://prove2.me/theorems/54f38eec-aebe-51ef-b2aa-558915534aa8
-- title:
--   Automorphic: le of le of nat Card eq two
-- statement:
--   The Automorphic construction uses the le of le of nat Card eq two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalSplit.lean#L86-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalSplit.lean#L86-L101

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
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]

theorem GroundTheory.Automorphic.le_of_le_of_natCard_eq_two {G : Type*} [CommGroup G] {A B : Subgroup G}
    (hA : Nat.card (G ⧸ A) = 2) (hB : Nat.card (G ⧸ B) = 2) (hAB : A ≤ B) : B ≤ A := by sorry
