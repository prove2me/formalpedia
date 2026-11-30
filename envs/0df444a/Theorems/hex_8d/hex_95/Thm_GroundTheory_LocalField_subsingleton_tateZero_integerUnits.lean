-- Prove2me | Theorems.hex_8d.hex_95.Thm_GroundTheory_LocalField_subsingleton_tateZero_integerUnits
-- name    : GroundTheory.LocalField.subsingleton_tateZero_integerUnits
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T07:51:11.051791+00:00
-- url     : https://prove2.me/theorems/8d95855a-2c0f-584e-bee5-56acb7df1f38
-- title:
--   Local Field: subsingleton tate Zero integer Units
-- statement:
--   The Local Field construction uses the subsingleton tate Zero integer Units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/UnramifiedNorms.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/UnramifiedNorms.lean#L50-L57

import Mathlib
import Definitions.hex_4a.hex_38.Def_GroundTheory_LocalFields_UnramifiedNormSurj
import Definitions.hex_8a.hex_03.Def_GroundTheory_LocalFields_UnitsGalois
import Definitions.hex_54.hex_47.Def_GroundTheory_LocalFields_CompleteTrivial
import Definitions.hex_e0.hex_f5.Def_GroundTheory_LocalFields_HilbertCyclic
import Definitions.hex_57.hex_69.Def_GroundTheory_LocalFields_UnramifiedNorms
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
open ValuativeRel IsLocalRing
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]

theorem GroundTheory.LocalField.subsingleton_tateZero_integerUnits [IsGalois K L] [IsUnramified K L] :
    Subsingleton (TateZero (L ≃ₐ[K] L) 𝒪[L]ˣ) := by sorry
