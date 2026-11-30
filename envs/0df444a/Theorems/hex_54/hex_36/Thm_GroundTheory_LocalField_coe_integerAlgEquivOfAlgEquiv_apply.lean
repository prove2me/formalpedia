-- Prove2me | Theorems.hex_54.hex_36.Thm_GroundTheory_LocalField_coe_integerAlgEquivOfAlgEquiv_apply
-- name    : GroundTheory.LocalField.coe_integerAlgEquivOfAlgEquiv_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:18:59.586715+00:00
-- url     : https://prove2.me/theorems/543654fa-55e6-59d7-b376-53bd9e3b3928
-- title:
--   Local Field: coe integer Alg Equiv Of Alg Equiv apply
-- statement:
--   The Local Field construction uses the coe integer Alg Equiv Of Alg Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorTransport.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorTransport.lean#L25-L27

import Mathlib
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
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
open ValuativeRel IsDiscreteValuationRing
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {L₁ : Type*} [Field L₁] [ValuativeRel L₁] [TopologicalSpace L₁] [IsNonarchimedeanLocalField L₁]
  [Algebra K L₁] [ValuativeExtension K L₁] [FiniteDimensional K L₁]
  {L₂ : Type*} [Field L₂] [ValuativeRel L₂] [TopologicalSpace L₂] [IsNonarchimedeanLocalField L₂]
  [Algebra K L₂] [ValuativeExtension K L₂] [FiniteDimensional K L₂]

theorem GroundTheory.LocalField.coe_integerAlgEquivOfAlgEquiv_apply (e : L₁ ≃ₐ[K] L₂) (x : 𝒪[L₁]) :
    (integerAlgEquivOfAlgEquiv e x : L₂) = e x := by sorry

attribute [defeq] GroundTheory.LocalField.coe_integerAlgEquivOfAlgEquiv_apply
