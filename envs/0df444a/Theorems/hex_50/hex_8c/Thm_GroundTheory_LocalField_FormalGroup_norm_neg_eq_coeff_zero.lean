-- Prove2me | Theorems.hex_50.hex_8c.Thm_GroundTheory_LocalField_FormalGroup_norm_neg_eq_coeff_zero
-- name    : GroundTheory.LocalField.FormalGroup.norm_neg_eq_coeff_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:01:45.990623+00:00
-- url     : https://prove2.me/theorems/508c3770-04d4-5e46-9664-213de58bff8c
-- title:
--   Formal Group: norm neg eq coeff zero
-- statement:
--   The Formal Group construction uses the norm neg eq coeff zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTatePrimitive.lean#L116-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTatePrimitive.lean#L116-L142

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
omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel Ω] [TopologicalSpace Ω]
  [IsValuativeTopology Ω] [ValuativeExtension K Ω]

theorem GroundTheory.LocalField.FormalGroup.norm_neg_eq_coeff_zero {E : IntermediateField K Ω} {a : Ω} (hE : E = K⟮a⟯) (ha : a ∈ E)
    {p : 𝒪[K][X]} (hpm : p.Monic) (hfin : Module.finrank K E = p.natDegree)
    (hp : aeval a (p.map (algebraMap 𝒪[K] K)) = 0) :
    Algebra.norm K (-(⟨a, ha⟩ : E)) = ((p.coeff 0 : 𝒪[K]) : K) := by sorry
