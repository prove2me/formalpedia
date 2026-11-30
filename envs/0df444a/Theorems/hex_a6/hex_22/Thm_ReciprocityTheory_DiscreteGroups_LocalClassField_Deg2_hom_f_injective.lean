-- Prove2me | Theorems.hex_a6.hex_22.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Deg2_hom_f_injective
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.Deg2.hom_f_injective
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:44:03.298892+00:00
-- url     : https://prove2.me/theorems/a6222ed7-ab0a-4be6-b0a4-a1e70c30b702
-- title:
--   Deg2: hom f injective
-- statement:
--   The Deg2 construction uses the hom f injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/HomFInjective.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/HomFInjective.lean#L14-L24

import Mathlib
import Definitions.hex_d8.hex_98.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CurriedCoboundaryEq
import Definitions.hex_83.hex_c8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_HomFInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField ReciprocityTheory.DiscreteGroups.LocalClassField.Deg2
open ReciprocityTheory.Coh ReciprocityTheory.Coh.InflationRestrictionInvariants ReciprocityTheory.Gal Cx Function
noncomputable section
universe u
variable {R : Type u} [CommRing R] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.Deg2.hom_f_injective {G' : Type u} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    {M : TRep R G} {M' : TRep R G'} (P : Pair M M') (hφ : Surjective P.φ) (hu : Injective P.u) (n : ℕ) :
    Injective (P.hom.f n) := by sorry
