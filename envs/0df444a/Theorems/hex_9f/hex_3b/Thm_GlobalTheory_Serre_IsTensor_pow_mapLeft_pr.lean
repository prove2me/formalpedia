-- Prove2me | Theorems.hex_9f.hex_3b.Thm_GlobalTheory_Serre_IsTensor_pow_mapLeft_pr
-- name    : GlobalTheory.Serre.IsTensor.pow_mapLeft_pr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:17:47.057537+00:00
-- url     : https://prove2.me/theorems/9f3b93cc-3c31-49f5-b096-200cc09dfd83
-- title:
--   Is Tensor: pow map Left pr
-- statement:
--   The Is Tensor construction uses the pow map Left pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/PowObjGeometricallyConnected.lean#L850-L865
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/PowObjGeometricallyConnected.lean#L850-L865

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
variable {O : Type} [CommRing O] {G G' H H' : Over S} [GrpObj G] [GrpObj G'] [GrpObj H] [GrpObj H']
variable [IsCommMonObj G] [IsCommMonObj G'] [IsCommMonObj H] [IsCommMonObj H']
open GlobalTheory.Serre.IsTensor
variable {a : OAct O G} {b : OAct O H} {b' : OAct O H'} {M M' : Type} [AddCommGroup M] [Module O M]
  [AddCommGroup M'] [Module O M']

theorem GlobalTheory.Serre.IsTensor.pow_mapLeft_pr {n k : ℕ} (p : IsPowGrp G' G n) (q : IsPowGrp H G k) (a : OAct O G)
    (A : Matrix (Fin k) (Fin n) O) (i : Fin k) :
    (pow p a).mapLeft (pow q a) (Matrix.toLin' A) ≫ q.pr i = ∏ j, p.pr j ≫ a.act (A i j) := by sorry
