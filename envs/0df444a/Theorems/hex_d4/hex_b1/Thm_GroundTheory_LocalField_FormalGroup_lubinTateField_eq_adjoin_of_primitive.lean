-- Prove2me | Theorems.hex_d4.hex_b1.Thm_GroundTheory_LocalField_FormalGroup_lubinTateField_eq_adjoin_of_primitive
-- name    : GroundTheory.LocalField.FormalGroup.lubinTateField_eq_adjoin_of_primitive
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:01:50.731527+00:00
-- url     : https://prove2.me/theorems/d4b1e62a-0a88-5626-b2f4-6299b6e35f0c
-- title:
--   Formal Group: lubin Tate Field eq adjoin of primitive
-- statement:
--   The Formal Group construction uses the lubin Tate Field eq adjoin of primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTatePrimitive.lean#L203-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTatePrimitive.lean#L203-L215

import Mathlib
import Definitions.hex_94.hex_bb.Def_GroundTheory_LocalFields_LubinTateTower
import Definitions.hex_18.hex_99.Def_GroundTheory_LocalFields_LubinTatePrimitive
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
open IntermediateField
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial Topology
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {π : 𝒪[K]} (hπ : Irreducible π) {f g : PowerSeries 𝒪[K]}
variable [IsSepClosed Ω]

theorem GroundTheory.LocalField.FormalGroup.lubinTateField_eq_adjoin_of_primitive (hf : IsLubinTateSeries π f) {n : ℕ}
    {l : IdealPoint Ω (lubinTateFormalGroup hπ hf)} (hl : l ∈ lubinTateTorsion Ω hf n)
    (hl' : l ∉ lubinTateTorsion Ω hf (n - 1)) :
    lubinTateField Ω hπ hf n = K⟮l.val⟯ := by sorry
