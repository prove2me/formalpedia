-- Prove2me | Theorems.hex_b7.hex_db.Thm_GlobalTheory_FinPl_DblInh_collapse_hyp
-- name    : GlobalTheory.FinPl.DblInh.collapse_hyp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:44:14.440198+00:00
-- url     : https://prove2.me/theorems/b7dbf47d-da4c-5cb7-b6b0-6ef4d45c495c
-- title:
--   Dbl Inh: collapse hyp
-- statement:
--   The Dbl Inh construction uses the collapse hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsSumFrame.lean#L109-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsSumFrame.lean#L109-L133

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_1b.hex_38.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SingleMemIdAt
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_68.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsSumFrame
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.DblInh
variable {D : D7}
attribute [local instance] GlobalTheory.FinPl.Model.relAt GlobalTheory.FinPl.Model.locAt

theorem GlobalTheory.FinPl.DblInh.collapse_hyp (A B : Type) [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A]
    [IsTopologicalGroup B] [T2Space A] [T2Space B] [CompactSpace B] (R₁ : Subgroup A) (R₂ : Subgroup B)
    (h₁ : IsClosed (R₁ : Set A)) (h₂ : IsClosed (R₂ : Set B)) :
    let G₁ : Subgroup (A × B) := (⊤ : Subgroup A).prod ⊥
    let G₂ : Subgroup (A × B) := (⊥ : Subgroup A).prod ⊤
    IsClosed (G₁ : Set (A × B)) ∧ IsClosed (G₂ : Set (A × B)) ∧ IsClosed (R₁.prod R₂ : Set (A × B)) ∧
      (∀ x ∈ G₁, ∀ y ∈ G₂, x * y = y * x) ∧ IsHomeomorph (fun x : G₁ × G₂ => (x.1 : A × B) * x.2) ∧
      (∀ r ∈ R₁.prod R₂, ∃ x ∈ R₁.prod R₂ ⊓ G₁, ∃ y ∈ R₁.prod R₂ ⊓ G₂, r = x * y) ∧ IsCompact (G₂ : Set (A × B)) ∧
      IsOpen ((G₂.subgroupOf G₂ : Subgroup G₂) : Set G₂) := by sorry
