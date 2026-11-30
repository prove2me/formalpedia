-- Prove2me | Theorems.hex_5d.hex_cb.Thm_GroundTheory_LocalField_normGroup_eq_comap
-- name    : GroundTheory.LocalField.normGroup_eq_comap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:52:37.121589+00:00
-- url     : https://prove2.me/theorems/5dcb2e99-0333-5c90-b0f0-18440bd63fe1
-- title:
--   Local Field: norm Group eq comap
-- statement:
--   The Local Field construction uses the norm Group eq comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ExistenceDictionary.lean#L83-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ExistenceDictionary.lean#L83-L88

import Mathlib
import Definitions.hex_ea.hex_7c.Def_GroundTheory_LocalFields_LocalReciprocityFinite
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
import Definitions.hex_df.hex_cb.Def_GroundTheory_LocalFields_ExistenceDictionary
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open Abstract
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
attribute [local instance] isDiscreteModule_units
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem GroundTheory.LocalField.normGroup_eq_comap (L : IntermediateField K Ω) [FiniteDimensional K L] :
    normGroup Ωˣ ⊤ (fixingOpenSubgroup L) =
      (normUnits K L).range.comap
        (baseUnitsEquiv (K := K) (Ω := Ω) : fixedModule Ωˣ (⊤ : Subgroup (Ω ≃ₐ[K] Ω)) →* Kˣ) := by sorry
