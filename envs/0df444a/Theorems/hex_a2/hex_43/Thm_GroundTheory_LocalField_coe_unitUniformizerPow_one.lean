-- Prove2me | Theorems.hex_a2.hex_43.Thm_GroundTheory_LocalField_coe_unitUniformizerPow_one
-- name    : GroundTheory.LocalField.coe_unitUniformizerPow_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:09:03.131964+00:00
-- url     : https://prove2.me/theorems/a24369f6-531f-5df3-88dc-7a52574e414c
-- title:
--   Local Field: coe unit Uniformizer Pow one
-- statement:
--   The Local Field construction uses the coe unit Uniformizer Pow one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity.lean#L30-L33

import Mathlib
import Definitions.hex_3b.hex_bf.Def_GroundTheory_LocalFields_LubinTateReciprocity_Descent
import Definitions.hex_24.hex_44.Def_GroundTheory_LocalFields_LocalAxiom
import Definitions.hex_c9.hex_fc.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityMap
import Definitions.hex_d3.hex_d4.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormFormula
import Definitions.hex_12.hex_69.Def_GroundTheory_LocalFields_LubinTateReciprocity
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
open PowerSeries IsLocalRing ValuativeRel GroundTheory.LocalField.FormalGroup IntermediateField
open GroundTheory GroundTheory.LocalField
open Abstract
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {π : 𝒪[K]}
omit [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem GroundTheory.LocalField.coe_unitUniformizerPow_one (hπ : Irreducible π) (u : 𝒪[K]ˣ) :
    ((unitUniformizerPow hπ u 1 : Kˣ) : K) = (((u : 𝒪[K]) * π : 𝒪[K]) : K) := by sorry
