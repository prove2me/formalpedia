-- Prove2me | Theorems.hex_96.hex_49.Thm_GroundTheory_LocalField_dense_zpowers_maximalUnramifiedExtensionFrobenius
-- name    : GroundTheory.LocalField.dense_zpowers_maximalUnramifiedExtensionFrobenius
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T08:22:29.811574+00:00
-- url     : https://prove2.me/theorems/964930eb-9900-4c39-89c3-0ff716762689
-- title:
--   Local Field: dense zpowers maximal Unramified Extension Frobenius
-- statement:
--   The Local Field construction uses the dense zpowers maximal Unramified Extension Frobenius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/MaximalUnramified.lean#L546-L562
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/MaximalUnramified.lean#L546-L562

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_0c.hex_c8.Def_GroundTheory_LocalFields_FiniteExtension
import Definitions.hex_44.hex_95.Def_GroundTheory_LocalFields_Uniqueness
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_25.hex_26.Def_GroundTheory_LocalFields_UnramifiedRootsOfUnity
import Definitions.hex_38.hex_fa.Def_GroundTheory_LocalFields_UnramifiedGalois
import Definitions.hex_40.hex_6f.Def_GroundTheory_LocalFields_UnramifiedExistence
import Definitions.hex_e8.hex_d0.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ProfiniteInteger
import Definitions.hex_25.hex_56.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ExistsEqNsmulOfProjEqZero
import Definitions.hex_26.hex_0b.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Frobenius
import Definitions.hex_18.hex_7a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Valuation
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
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
open ValuativeRel IntermediateField GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω]
variable [HasUnramifiedRoots K Ω]
variable [IsGalois K Ω]

theorem GroundTheory.LocalField.dense_zpowers_maximalUnramifiedExtensionFrobenius :
    Dense (Subgroup.zpowers (maximalUnramifiedExtensionFrobenius K Ω) :
      Set (maximalUnramifiedExtension K Ω ≃ₐ[K] maximalUnramifiedExtension K Ω)) := by sorry
