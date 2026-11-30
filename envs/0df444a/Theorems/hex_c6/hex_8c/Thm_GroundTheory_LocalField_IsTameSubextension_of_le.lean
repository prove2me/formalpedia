-- Prove2me | Theorems.hex_c6.hex_8c.Thm_GroundTheory_LocalField_IsTameSubextension_of_le
-- name    : GroundTheory.LocalField.IsTameSubextension.of_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T13:06:09.162175+00:00
-- url     : https://prove2.me/theorems/c68c88fc-0107-59f0-a5a7-56acae595bc9
-- title:
--   Is Tame Subextension: of le
-- statement:
--   The Is Tame Subextension construction uses the of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/TameExtension.lean#L120-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/TameExtension.lean#L120-L130

import Mathlib
import Definitions.hex_24.hex_45.Def_GroundTheory_LocalFields_ExtensionsOfDegree
import Definitions.hex_95.hex_d3.Def_GroundTheory_LocalFields_RamificationTameStructure
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_40.hex_6f.Def_GroundTheory_LocalFields_UnramifiedExistence
import Definitions.hex_42.hex_18.Def_GroundTheory_LocalFields_Unramified
import Definitions.hex_68.hex_ab.Def_GroundTheory_LocalFields_TameExtension
import Theorems.hex_85.hex_bd.Thm_GroundTheory_LocalField_IsUnramified_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IntermediateField ValuativeRel
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]

theorem GroundTheory.LocalField.IsTameSubextension.of_le {E F : IntermediateField K Ω} (hF : IsTameSubextension F)
    (h : E ≤ F) : IsTameSubextension E := by sorry
