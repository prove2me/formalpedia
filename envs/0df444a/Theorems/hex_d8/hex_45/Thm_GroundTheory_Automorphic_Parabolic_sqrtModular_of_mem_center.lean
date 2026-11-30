-- Prove2me | Theorems.hex_d8.hex_45.Thm_GroundTheory_Automorphic_Parabolic_sqrtModular_of_mem_center
-- name    : GroundTheory.Automorphic.Parabolic.sqrtModular_of_mem_center
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:33:30.443744+00:00
-- url     : https://prove2.me/theorems/d84515db-8880-5a99-b8c7-b3b6a0435313
-- title:
--   Parabolic: sqrt Modular of mem center
-- statement:
--   The Parabolic construction uses the sqrt Modular of mem center property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalSplitting.lean#L52-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalSplitting.lean#L52-L60

import Mathlib
import Definitions.hex_71.hex_22.Def_GroundTheory_AutomorphicForms_CuspidalSplittingIsotypic
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_77.hex_de.Def_GroundTheory_AutomorphicForms_LeviStagesExact
import Definitions.hex_2f.hex_e1.Def_GroundTheory_AutomorphicForms_CuspidalSplitting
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
open GroundTheory.Automorphic.Parabolic
open Function Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

theorem GroundTheory.Automorphic.Parabolic.sqrtModular_of_mem_center {α : Type*} [LinearOrder α] {β : Fin n → α}
    {z : GL (Fin n) F} (hz : z ∈ Subgroup.center (GL (Fin n) F)) :
    sqrtModular F n β ⟨z, levi_le_blockUpper (center_le_levi β hz)⟩ = 1 := by sorry
