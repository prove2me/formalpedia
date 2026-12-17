-- Prove2me | Theorems.hex_84.hex_0a.Thm_GlobalTheory_T_de_rham_to_h1_structure_surjective_abelian
-- name    : GlobalTheory.T.de_rham_to_h1_structure_surjective_abelian
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:28:22.322631+00:00
-- url     : https://prove2.me/theorems/840a3400-a39d-5b23-aef1-a8d29052311c
-- title:
--   T: de rham to h1 structure surjective abelian
-- statement:
--   The T construction uses the de rham to h1 structure surjective abelian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamToH1StructureSurjectiveAbelianStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamToH1StructureSurjectiveAbelianStatement.lean#L11-L12

import Mathlib
import Definitions.hex_74.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamToH1StructureSurjectiveAbelian
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_8a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamToH1StructureSurjectiveAbelianStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.de_rham_to_h1_structure_surjective_abelian : GlobalTheory.Published.AbelianHodgeDeRham → ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → Function.Surjective (toH1O (A.hom ≫ 𝟙 _)) := by sorry
