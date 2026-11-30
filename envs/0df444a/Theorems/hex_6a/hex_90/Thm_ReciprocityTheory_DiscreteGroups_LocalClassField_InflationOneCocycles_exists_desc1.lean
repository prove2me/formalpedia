-- Prove2me | Theorems.hex_6a.hex_90.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_InflationOneCocycles_exists_desc1
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.InflationOneCocycles.exists_desc1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:18:34.132482+00:00
-- url     : https://prove2.me/theorems/6a903aea-5807-5373-a199-08e570a5301d
-- title:
--   Inflation One Cocycles: exists desc1
-- statement:
--   The Inflation One Cocycles construction uses the exists desc1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/UnramA.lean#L31-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/UnramA.lean#L31-L44

import Mathlib
import Definitions.hex_85.hex_fe.Def_ReciprocityTheory_NeutralLocalFields_Duality
import Definitions.hex_de.hex_b8.Def_ReciprocityTheory_GroupCohomology_LengthKerEqCoker
import Definitions.hex_1b.hex_cd.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnramA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField ReciprocityTheory.DiscreteGroups.LocalClassField.InflationOneCocycles
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
noncomputable section
variable {R : Type} [CommRing R] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) [N.Normal] {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  (rho : Representation R G M)
variable {N rho}

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.InflationOneCocycles.exists_desc1 (hN : ∀ σ ∈ N, ∀ m, rho σ m = m) (c : G → M) (hc : c ∈ Z1 rho) (h0 : ∀ σ ∈ N, c σ = 0) :
    ∃ c' : G ⧸ N → M, c' ∈ ReciprocityTheory.Gal.Z1 (qRho N rho hN) ∧ ∀ g, c' (QuotientGroup.mk g) = c g := by sorry
