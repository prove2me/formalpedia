-- Prove2me | Theorems.hex_a6.hex_5a.Thm_GroundTheory_LocalField_restrictAb_topologicalAbelianizationEquiv_eq_abelianRestrict
-- name    : GroundTheory.LocalField.restrictAb_topologicalAbelianizationEquiv_eq_abelianRestrict
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:10:14.001381+00:00
-- url     : https://prove2.me/theorems/a65abb5c-ec02-5eb4-ab3f-0806f6f3d679
-- title:
--   Local Field: restrict Ab topological Abelianization Equiv eq abelian Restrict
-- statement:
--   The Local Field construction uses the restrict Ab topological Abelianization Equiv eq abelian Restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinMap.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinMap.lean#L35-L41

import Mathlib
import Definitions.hex_56.hex_2b.Def_GroundTheory_LocalFields_MaximalAbelianExtension
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_7c.hex_51.Def_GroundTheory_LocalFields_Existence
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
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
open Abstract ValuativeRel GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem GroundTheory.LocalField.restrictAb_topologicalAbelianizationEquiv_eq_abelianRestrict (L : IntermediateField K Ω)
    [FiniteDimensional K L] [IsAbelianGalois K L] (g : TopologicalAbelianization (Ω ≃ₐ[K] Ω)) :
    restrictAb L (le_maximalAbelianExtension L) (topologicalAbelianizationEquiv K Ω g) =
      abelianRestrict L g := by sorry
