-- Prove2me | Theorems.hex_51.hex_42.Thm_GlobalTheory_PtExt_mem_F1prim_of_rigToExt_eq_zero_of_pow_eq_zero
-- name    : GlobalTheory.PtExt.mem_F1prim_of_rigToExt_eq_zero_of_pow_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T23:01:16.556473+00:00
-- url     : https://prove2.me/theorems/51426968-3b94-590a-92b4-5189ad0db23a
-- title:
--   Pt Ext: mem F1prim of rig To Ext eq zero of pow eq zero
-- statement:
--   The Pt Ext construction uses the mem F1prim of rig To Ext eq zero of pow eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusCanonicalLiftPrimitiveHodge.lean#L23-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusCanonicalLiftPrimitiveHodge.lean#L23-L55

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsCharZero
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_52.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTwoPointFunctionMultiplesNaturalCharP
import Definitions.hex_31.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFaithfullyFlatPowEq
import Definitions.hex_40.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquare
import Definitions.hex_6f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHodgeFiltrationIffPointwiseCoboundary
import Definitions.hex_2a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCocycleOnPointsIsCocycleAndEvalEq
import Definitions.hex_c2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymmetricTwoCocycleOfAdditiveStructureTorsor
import Definitions.hex_02.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagSumCoc
import Definitions.hex_e4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLiftMulByNatConvPowerComulEqSucc
import Definitions.hex_96.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusCanonicalLiftPrimitiveHodge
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

theorem GlobalTheory.PtExt.mem_F1prim_of_rigToExt_eq_zero_of_pow_eq_zero : ∀ (p : ℕ) [Fact p.Prime]  (R : Type) [CommRing R] (N : ℕ),
    (p : R) ^ N = 0 → ∀ (A : Over (Sp R)) [GrpObj A], IsAbelianScheme A → ∀ (G : PDivGroup p R)
    (t : G.TorsionTower A) (c : primDR A) (x : G.RigExt), IsCan t c x → G.rigToExt x = 0 → c ∈ PrimitiveSubmodule A := by sorry
