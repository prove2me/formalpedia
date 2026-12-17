-- Prove2me | Theorems.hex_bc.hex_7b.Thm_GlobalTheory_PtExt_surjective_of_isCan_field
-- name    : GlobalTheory.PtExt.surjective_of_isCan_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:59:59.941654+00:00
-- url     : https://prove2.me/theorems/bc7b4ef1-525c-5d71-8aac-8082308cba81
-- title:
--   Pt Ext: surjective of is Can field
-- statement:
--   The Pt Ext construction uses the surjective of is Can field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveHodgeToPdivisibleOmegaSurjective.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveHodgeToPdivisibleOmegaSurjective.lean#L18-L25

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsCharZero
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_22.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLieSequenceExactAbelianScheme
import Definitions.hex_db.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineSmoothLiftOfRelations
import Definitions.hex_7d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallApplyHodgePrimitiveEqZeroStatement
import Definitions.hex_5f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveHodgeToPdivisibleOmegaSurjective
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
open GlobalTheory GlobalTheory.PtExt

theorem GlobalTheory.PtExt.surjective_of_isCan_field : GlobalTheory.Published.AbelianHodgeDeRham → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], (p : K) = 0 → ∀ (A : Over (Sp K)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → ∀ (G : PDivGroup p K) (t : G.TorsionTower A) (ψ : PrimitiveSubmodule A →ₗ[K] G.omega), (∀ c : PrimitiveSubmodule A, IsCan t c.1 (G.rigOfOmega (ψ c))) → Function.Surjective ψ := by sorry
