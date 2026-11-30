-- Prove2me | Theorems.hex_80.hex_02.Thm_GroundTheory_LocalField_FormalGroup_valuation_algebraMap_lt_one_of_irreducible
-- name    : GroundTheory.LocalField.FormalGroup.valuation_algebraMap_lt_one_of_irreducible
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:32:58.397182+00:00
-- url     : https://prove2.me/theorems/800270fc-a97b-53e0-acfe-3a270a87b82f
-- title:
--   Formal Group: valuation algebra Map lt one of irreducible
-- statement:
--   The Formal Group construction uses the valuation algebra Map lt one of irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L136-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L136-L139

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

theorem GroundTheory.LocalField.FormalGroup.valuation_algebraMap_lt_one_of_irreducible (hπ : Irreducible π) :
    valuation L (algebraMap K L (π : K)) < 1 := by sorry
