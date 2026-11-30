-- Prove2me | Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
-- name    : GlobalTheory.Serre.IsTensor.ofRetract_tmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:08:32.499955+00:00
-- url     : https://prove2.me/theorems/89899496-9b1e-5683-a05f-179b7b2ff8d7
-- title:
--   Is Tensor: of Retract tmul
-- statement:
--   The Is Tensor construction uses the of Retract tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/PowObjGeometricallyConnected.lean#L1131-L1136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/PowObjGeometricallyConnected.lean#L1131-L1136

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
variable {K : Over S} [GrpObj K]
variable {O : Type} [CommRing O] {H : Over S} [GrpObj H]

theorem GlobalTheory.Serre.IsTensor.ofRetract_tmul {G : Over S} [GrpObj G] [IsCommMonObj G] [IsCommMonObj K]
    [IsCommMonObj H] {a : OAct O G} {b : OAct O H} {c : OAct O K} {M N : Type} [AddCommGroup M]
    [Module O M] [AddCommGroup N] [Module O N] (k : IsTensor K c G a N) (s : M →ₗ[O] N)
    (t : N →ₗ[O] M) (hst : t ∘ₗ s = LinearMap.id) {i : H ⟶ K} {r : K ⟶ H} (hi : IsLinearHom b c i)
    (hr : IsLinearHom c b r) (hir : i ≫ r = 𝟙 H) (hri : r ≫ i = k.mapLeft k (s ∘ₗ t)) (m : M) :
    (k.ofRetract s t hst hi hr hir hri).tmul m = k.tmul (s m) ≫ r := by sorry

attribute [defeq] GlobalTheory.Serre.IsTensor.ofRetract_tmul
