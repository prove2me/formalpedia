-- Prove2me | Theorems.hex_74.hex_5b.Thm_GlobalTheory_PDivGroup_eq_zero_of_forall_apply_psi_eq_zero
-- name    : GlobalTheory.PDivGroup.eq_zero_of_forall_apply_psi_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:54:55.948436+00:00
-- url     : https://prove2.me/theorems/745b5400-3328-5ce6-993f-ca4ca8213d64
-- title:
--   PDiv Group: eq zero of forall apply psi eq zero
-- statement:
--   The PDiv Group construction uses the eq zero of forall apply psi eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfForallApplyHodgePrimitiveEqZero.lean#L23-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfForallApplyHodgePrimitiveEqZero.lean#L23-L42

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsCharZero
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_5c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiePairingCanonicalRigidifiedExtensionTangent
import Definitions.hex_8e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteSpanNatCastOfIsNilpotent
import Definitions.hex_7c.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieCorrOfPowEqZero
import Definitions.hex_d3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallApplyHodgePrimitiveEqZero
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
open GlobalTheory GlobalTheory.PDivGroup

theorem GlobalTheory.PDivGroup.eq_zero_of_forall_apply_psi_eq_zero : ∀ (p : ℕ) [Fact p.Prime]  (R : Type) [CommRing R] (N : ℕ), (p : R) ^ N = 0 → ∀ (A : Over (Sp R)) [GrpObj A], IsAbelianScheme A → LieExact A → ∀ (G : PDivGroup p R) (t : G.TorsionTower A) (ψ : PrimitiveSubmodule A →ₗ[R] G.omega), (∀ c : PrimitiveSubmodule A, IsCan t c.1 (G.rigOfOmega (ψ c))) → ∀ x : G.Lie, (∀ c, x (ψ c) = 0) → x = 0 := by sorry
