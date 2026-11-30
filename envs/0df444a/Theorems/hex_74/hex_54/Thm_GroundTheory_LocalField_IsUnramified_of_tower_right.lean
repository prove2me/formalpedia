-- Prove2me | Theorems.hex_74.hex_54.Thm_GroundTheory_LocalField_IsUnramified_of_tower_right
-- name    : GroundTheory.LocalField.IsUnramified.of_tower_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T12:59:05.346863+00:00
-- url     : https://prove2.me/theorems/7454e651-a1e7-4057-8c6b-b58c084e1378
-- title:
--   Is Unramified: of tower right
-- statement:
--   The Is Unramified construction uses the of tower right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/UnramifiedDefs.lean#L78-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/UnramifiedDefs.lean#L78-L79

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_88.hex_9a.Def_GroundTheory_LocalFields_UnramifiedDefs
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
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable (K L M : Type*) [Field K] [ValuativeRel K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
  [ValuativeExtension K L] [ValuativeExtension L M] [ValuativeExtension K M]
  [FiniteDimensional L M]

theorem GroundTheory.LocalField.IsUnramified.of_tower_right [IsUnramified K M] : IsUnramified L M := by sorry
