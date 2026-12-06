-- Prove2me | Theorems.hex_8f.hex_39.Thm_GlobalTheory_SemiAbelianTower_mapDeg_eq_pow_mul_card
-- name    : GlobalTheory.SemiAbelianTower.mapDeg_eq_pow_mul_card
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:06:00.845774+00:00
-- url     : https://prove2.me/theorems/8f395f3b-5732-553b-9b65-dbb3f72fde85
-- title:
--   Semi Abelian Tower: map Deg eq pow mul card
-- statement:
--   The Semi Abelian Tower construction uses the map Deg eq pow mul card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapDegEqPowMulCard.lean#L97-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapDegEqPowMulCard.lean#L97-L141

import Mathlib
import Definitions.hex_86.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPdivGroupForPoint
import Definitions.hex_db.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MapDegreeEqExpCharPowMulCardKernel
import Definitions.hex_ed.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsPullbackPow
import Definitions.hex_98.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankSecPullSandwich
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
import Definitions.hex_8e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapDegEqPowMulCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.ZV GlobalTheory.DegKer
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SemiAbelianTower

theorem GlobalTheory.SemiAbelianTower.mapDeg_eq_pow_mul_card (K : Type) [Field K] [IsAlgClosed K] (G : Over (Sp K)) [GrpObj G]
    [IsIntegral G.left] [LocallyOfFiniteType G.hom] (α : G ⟶ G) [IsMonHom α] [IsFinite α.left] :
    Finite {x : Out.baseOver (Sp K) ⟶ G // x ≫ α = 1} ∧
      ∃ e : ℕ, MapDeg α.left (ringExpChar K ^ e * Nat.card {x : Out.baseOver (Sp K) ⟶ G // x ≫ α = 1}) := by sorry
