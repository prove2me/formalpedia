-- Prove2me | Theorems.hex_90.hex_1a.Thm_GlobalTheory_PtExt_pullTwo_mulBy_pow_self
-- name    : GlobalTheory.PtExt.pullTwo_mulBy_pow_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:59:45.273692+00:00
-- url     : https://prove2.me/theorems/901a2d98-94e5-535e-9ee3-c26f9fef19ae
-- title:
--   Pt Ext: pull Two mul By pow self
-- statement:
--   The Pt Ext construction uses the pull Two mul By pow self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDeRhamClassOfRigidifiedExtension.lean#L27-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDeRhamClassOfRigidifiedExtension.lean#L27-L42

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsCharZero
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCocyclesOmega
import Definitions.hex_42.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneDiagSumEq
import Definitions.hex_02.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagSumCoc
import Definitions.hex_6f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsCharTorsVal
import Definitions.hex_b3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupCocycleMemCobRangeOfDiagonalSumZeroStatement
import Definitions.hex_a8.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveDeRhamClassTorsionCharacterStatement
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeRhamClassOfRigidifiedExtension
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift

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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PtExt

theorem GlobalTheory.PtExt.pullTwo_mulBy_pow_self (p : ℕ) (R : Type) [CommRing R] (G : PDivGroup p R) (n : ℕ)
    (c : G.A n ⊗[R] G.A n) :
    pullbackTwo (mulBy R (G.A n) (p ^ n)) c =
      (Algebra.TensorProduct.lift (Bialgebra.counitAlgHom R (G.A n)) (Bialgebra.counitAlgHom R (G.A n))
        (fun _ _ ↦ Commute.all _ _) c) • (1 : G.A n ⊗[R] G.A n) := by sorry
