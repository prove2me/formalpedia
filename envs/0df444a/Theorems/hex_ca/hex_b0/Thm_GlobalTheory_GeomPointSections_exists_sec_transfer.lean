-- Prove2me | Theorems.hex_ca.hex_b0.Thm_GlobalTheory_GeomPointSections_exists_sec_transfer
-- name    : GlobalTheory.GeomPointSections.exists_sec_transfer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:05:54.578882+00:00
-- url     : https://prove2.me/theorems/cab00c67-0d6c-4830-833e-be2155cb9c7b
-- title:
--   Geom Point Sections: exists sec transfer
-- statement:
--   The Geom Point Sections construction uses the exists sec transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/SecMInvariantEqBotOrUnivAtGeometricPoint.lean#L19-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/SecMInvariantEqBotOrUnivAtGeometricPoint.lean#L19-L56

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.GeomPointSections
variable {X X' Y Y' : Scheme.{0}}

theorem GlobalTheory.GeomPointSections.exists_sec_transfer {M : LB Y} {N : LB Y'} (hM : M.IsLB) (hN : N.IsLB) (k : Y ⟶ Y')
    (c : ∀ (Z : Scheme.{0}) (_ : Z ⟶ Y) (z : Z), M.ι → N.ι → (Z.presheaf.stalk z)ˣ)
    (hc : ∀ p q, ∃ u : Γ(Y, M.U p ⊓ k ⁻¹ᵁ N.U q)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z),
      r z ∈ M.U p → k (r z) ∈ N.U q → gm r z _ u = c Z r z p q)
    (htr : ∀ (y : Y) p p' q q', y ∈ M.U p → y ∈ M.U p' → k y ∈ N.U q → k y ∈ N.U q' →
      c Y (𝟙 Y) y p q = gm (𝟙 Y) y (M.U p ⊓ M.U p') (M.g p p') *
        (gm (𝟙 Y ≫ k) y (N.U q ⊓ N.U q') (N.g q q'))⁻¹ * c Y (𝟙 Y) y p' q')
    (s : LB.Sec N) : ∃ s' : LB.Sec M, ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) p q,
      r z ∈ M.U p → k (r z) ∈ N.U q →
      gs r z _ (s'.f p) = (c Z r z p q).val * gs (r ≫ k) z _ (s.f q) := by sorry
