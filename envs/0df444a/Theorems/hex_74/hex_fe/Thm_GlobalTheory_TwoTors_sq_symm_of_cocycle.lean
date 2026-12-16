-- Prove2me | Theorems.hex_74.hex_fe.Thm_GlobalTheory_TwoTors_sq_symm_of_cocycle
-- name    : GlobalTheory.TwoTors.sq_symm_of_cocycle
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:51:41.157653+00:00
-- url     : https://prove2.me/theorems/74fe460d-becc-5b4b-89af-024a11d7f8a2
-- title:
--   Two Tors: sq symm of cocycle
-- statement:
--   The Two Tors construction uses the sq symm of cocycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitKillingSquareTripleFibreCocycleMulTwo.lean#L19-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitKillingSquareTripleFibreCocycleMulTwo.lean#L19-L57

import Mathlib
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulIncl
import Definitions.hex_06.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricTwoCocycleFiniteCommGroupSchemeCoboundaStatement
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleFiberProductOverMulTwoIsPullbackStatement
import Definitions.hex_36.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseGlobalUnitAbelianSchemeBaseChangeStatement
import Definitions.hex_21.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitKillingSquareTripleFibreCocycleMulTwo
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PolRoot
open GlobalTheory.LBDescent GlobalTheory.DescNorm
open GlobalTheory GlobalTheory.TwoTors

theorem GlobalTheory.TwoTors.sq_symm_of_cocycle {G M : Type} [CommGroup G] [CommGroup M] (c : G → G → M)
    (hc : ∀ x y z, c x y * c (x * y) z = c y z * c x (y * z)) (h2 : ∀ x : G, x ^ 2 = 1) (x y : G) :
    c x y ^ 2 = c y x ^ 2 := by sorry
