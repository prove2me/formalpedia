-- Prove2me | Theorems.hex_57.hex_64.Thm_GlobalTheory_PtExt_exists_isCan_rigToExt_eq
-- name    : GlobalTheory.PtExt.exists_isCan_rigToExt_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T23:08:46.332599+00:00
-- url     : https://prove2.me/theorems/5764fd13-7f1f-52a0-8d7e-7c1c660a20f5
-- title:
--   Pt Ext: exists is Can rig To Ext eq
-- statement:
--   The Pt Ext construction uses the exists is Can rig To Ext eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDeRhamClassOfRigidifiedExtension.lean#L44-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDeRhamClassOfRigidifiedExtension.lean#L44-L66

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

theorem GlobalTheory.PtExt.exists_isCan_rigToExt_eq : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (N : ℕ), (p : R) ^ N = 0 →
    ∀ (A : Over (Sp R)) [GrpObj A], IsAbelianScheme A → AllPrim (dp0 R) (𝟙 _) A →
    Function.Surjective (toH1O (A.hom ≫ 𝟙 _)) → ∀ (G : PDivGroup p R) (t : G.TorsionTower A) (x : G.RigExt),
    ∃ (c : primDR A) (x' : G.RigExt), IsCan t c x' ∧ G.rigToExt x' = G.rigToExt x := by sorry
