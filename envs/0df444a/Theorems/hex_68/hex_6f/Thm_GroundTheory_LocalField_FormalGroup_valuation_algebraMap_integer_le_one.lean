-- Prove2me | Theorems.hex_68.hex_6f.Thm_GroundTheory_LocalField_FormalGroup_valuation_algebraMap_integer_le_one
-- name    : GroundTheory.LocalField.FormalGroup.valuation_algebraMap_integer_le_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:32:57.996652+00:00
-- url     : https://prove2.me/theorems/686f601b-a0ca-519b-924b-12a513c19c0c
-- title:
--   Formal Group: valuation algebra Map integer le one
-- statement:
--   The Formal Group construction uses the valuation algebra Map integer le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L131-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L131-L133

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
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
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : Type*} [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
variable {π : 𝒪[K]}
omit [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem GroundTheory.LocalField.FormalGroup.valuation_algebraMap_integer_le_one (c : 𝒪[K]) :
    valuation L (algebraMap K L (c : K)) ≤ 1 := by sorry
