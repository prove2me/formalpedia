-- Prove2me | Theorems.hex_c8.hex_6d.Thm_GlobalTheory_PtExtNat_lift_eq_two
-- name    : GlobalTheory.PtExtNat.lift_eq_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:54:08.712505+00:00
-- url     : https://prove2.me/theorems/c86dcbca-9fc3-5447-8daf-ce8192a5a4d9
-- title:
--   Pt Ext Nat: lift eq two
-- statement:
--   The Pt Ext Nat construction uses the lift eq two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalRigidifiedExtensionPullbackNaturality.lean#L131-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalRigidifiedExtensionPullbackNaturality.lean#L131-L143

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_c2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleTensorLiftApplyEqTwoPointValueStatement
import Definitions.hex_83.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCocycleOnPointsIsCocycleAndEvalEqStatement
import Definitions.hex_b5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCocycleCotangentValueBaseChangeNaturaStatement
import Definitions.hex_0d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalRigidifiedExtensionPullbackNaturality
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_b4.hex_8a.Thm_GlobalTheory_HermFrame_IsHermFrame_two
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_83.hex_8f.Thm_GlobalTheory_ThetaCompare_Reg_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PtExtNat
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'}
variable {A : Over (Sp R)} [GrpObj A] {A' : Over (Sp R')} [GrpObj A'] {φ : A'.left ⟶ A.left}
  {m : GrpMor (dp0 R) (𝟙 _) A (dp0 R') (𝟙 _) A' σ (spMap σ) φ}
variable {p : ℕ} {G : PDivGroup p R} {G' : PDivGroup p R'} {t : G.TorsionTower A} {t' : G'.TorsionTower A'}

theorem GlobalTheory.PtExtNat.lift_eq_two (n : ℕ) (c : G.A n ⊗[R] G.A n) :
    letI := via σ (G'.A n ⊗[R'] G'.A n)
    Algebra.TensorProduct.lift (sL σ m t t' n) (sRt σ m t t' n) (fun _ _ ↦ Commute.all _ _) c =
      ((t'.semiHom t m).app n).two c := by sorry
