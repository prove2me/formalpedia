-- Prove2me | Theorems.hex_4a.hex_ab.Thm_GlobalTheory_Serre_IsTensor_exists_isLinearPullback
-- name    : GlobalTheory.Serre.IsTensor.exists_isLinearPullback
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:10:54.46088+00:00
-- url     : https://prove2.me/theorems/4aabab52-b63e-446d-a265-2771bdb3b32b
-- title:
--   Is Tensor: exists is Linear Pullback
-- statement:
--   The Is Tensor construction uses the exists is Linear Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/PowObjGeometricallyConnected.lean#L979-L987
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/PowObjGeometricallyConnected.lean#L979-L987

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ec.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegProd
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_be.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentation
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Serre
variable {S : Scheme.{0}}
variable {O : Type} [CommRing O] {S' : Scheme.{0}} {G H : Over S} {G₁ H₁ : Over S'}
  [GrpObj G] [GrpObj H] [GrpObj G₁] [GrpObj H₁]
variable [IsCommMonObj G] [IsCommMonObj H] [IsCommMonObj G₁] [IsCommMonObj H₁]
  {a : OAct O G} {b : OAct O H} {a₁ : OAct O G₁} {b₁ : OAct O H₁} {f : S' ⟶ S}
  {φ : G₁.left ⟶ G.left} {ψ : H₁.left ⟶ H.left}
open GlobalTheory.Serre.IsTensor
variable {M : Type} [AddCommGroup M] [Module O M]

theorem GlobalTheory.Serre.IsTensor.exists_isLinearPullback (h : IsTensor H b G a M) (h₁ : IsTensor H₁ b₁ G₁ a₁ M)
    (hφ : IsLinearPullback a₁ a f φ) :
    ∃ ψ : H₁.left ⟶ H.left, IsLinearPullback b₁ b f ψ ∧
      ∀ m : M, (h₁.tmul m).left ≫ ψ = φ ≫ (h.tmul m).left := by sorry
