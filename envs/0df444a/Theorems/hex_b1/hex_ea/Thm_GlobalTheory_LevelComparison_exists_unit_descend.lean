-- Prove2me | Theorems.hex_b1.hex_ea.Thm_GlobalTheory_LevelComparison_exists_unit_descend
-- name    : GlobalTheory.LevelComparison.exists_unit_descend
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:08:45.572828+00:00
-- url     : https://prove2.me/theorems/b1ea99f7-7330-4106-a223-3809c82e289f
-- title:
--   Level Comparison: exists unit descend
-- statement:
--   The Level Comparison construction uses the exists unit descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/UniformisationPolarisationsAgreeAtLevel.lean#L137-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/UniformisationPolarisationsAgreeAtLevel.lean#L137-L153

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_af.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFourthSide
import Definitions.hex_dc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RigidifiedIsoRespectsCubeAndSymmetry
import Definitions.hex_03.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariantStatement
import Definitions.hex_5c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationPolarisationsAgreeAtLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LevelComparison
open TopologicalSpace ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y : Scheme.{0}} (q : X ⟶ Y) [Flat q] [Surjective q]

theorem GlobalTheory.LevelComparison.exists_unit_descend [QuasiCompact q] (V : Y.Opens) (W : X.Opens) (hW : q ⁻¹ᵁ V ≤ W) (s : Γ(X, W)ˣ)
    (hs : ∀ (Z : Scheme.{0}) (g₁ g₂ : Z ⟶ X) (z : Z), g₁ ≫ q = g₂ ≫ q → q (g₂ z) ∈ V →
      gm g₁ z W s = gm g₂ z W s) :
    ∃ t : Γ(Y, V)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z), q (r z) ∈ V → gm (r ≫ q) z V t = gm r z W s := by sorry
