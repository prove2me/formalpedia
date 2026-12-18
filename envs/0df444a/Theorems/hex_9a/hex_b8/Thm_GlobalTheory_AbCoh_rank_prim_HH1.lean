-- Prove2me | Theorems.hex_9a.hex_b8.Thm_GlobalTheory_AbCoh_rank_prim_HH1
-- name    : GlobalTheory.AbCoh.rank_prim_HH1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:57:34.620417+00:00
-- url     : https://prove2.me/theorems/9ab86abe-e09b-5940-bedb-6e5d7648c7ba
-- title:
--   Ab Coh: rank prim HH1
-- statement:
--   The Ab Coh construction uses the rank prim HH1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamH1RankPrimitive.lean#L42-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamH1RankPrimitive.lean#L42-L70

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_d6.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpObjPullbackAxesCohomologyProjectionsStatement
import Definitions.hex_a2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeOneFormFrameAndSquareStatement
import Definitions.hex_2d.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeGlobalOneFormsClosedStatement
import Definitions.hex_3b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamToStructureH1SurjectiveStatement
import Definitions.hex_fa.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfFormInjectiveOfH0Const
import Definitions.hex_6d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FgProjectiveConstantRankExtensionAndProdStatement
import Definitions.hex_c2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveOfSplitInjectiveFgProjectiveConstantRanStatement
import Definitions.hex_7b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianStructureCohomologyStatementStatement
import Definitions.hex_a9.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeGlobalOneFormsProjectiveRankStatement
import Definitions.hex_05.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamH1RankPrimitive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AbCoh

theorem GlobalTheory.AbCoh.rank_prim_HH1 : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A →
    SmoothOfRelativeDimension g A.hom → FP R (HH1 A.hom) (2 * g) ∧ DeRhamH1Primitive A := by sorry
