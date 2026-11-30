-- Prove2me | Theorems.hex_5e.hex_5f.Thm_GlobalTheory_SecRingIso_Corresp_unique_affine
-- name    : GlobalTheory.SecRingIso.Corresp.unique_affine
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:06:45.273229+00:00
-- url     : https://prove2.me/theorems/5e5ff48a-5483-4f8b-b5e3-a20c1c41dab0
-- title:
--   Corresp: unique affine
-- statement:
--   The Corresp construction uses the unique affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfSectionRingEquiv.lean#L289-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfSectionRingEquiv.lean#L289-L310

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.SecRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm TopologicalSpace
variable {X X' Y Z : Scheme.{0}} {L : LB X} {L' : LB X'} {n m k : ℕ}
variable {θ : ∀ n : ℕ, 1 ≤ n → (H0 L' n ≃ H0 L n)} {φ φ₁ φ₂ : Z ⟶ X} {ψ : Z ⟶ X'}

theorem GlobalTheory.SecRingIso.Corresp.unique_affine [CompactSpace X] [QuasiSeparatedSpace X] (hL : L.IsLB) (h₁ : Corresp θ φ₁ ψ)
    (h₂ : Corresp θ φ₂ ψ) (hn : 1 ≤ n) (σ : H0 L n) (hσ : IsAffineOpen (nonzeroLocus σ))
    (hφ : ∀ z, φ₁ z ∈ nonzeroLocus σ) : φ₁ = φ₂ := by sorry
