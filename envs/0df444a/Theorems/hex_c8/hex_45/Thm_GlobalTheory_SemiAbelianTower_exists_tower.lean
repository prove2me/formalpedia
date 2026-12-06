-- Prove2me | Theorems.hex_c8.hex_45.Thm_GlobalTheory_SemiAbelianTower_exists_tower
-- name    : GlobalTheory.SemiAbelianTower.exists_tower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:11:09.824525+00:00
-- url     : https://prove2.me/theorems/c845cc08-33c7-5920-98f8-864b43e9389b
-- title:
--   Semi Abelian Tower: exists tower
-- statement:
--   The Semi Abelian Tower construction uses the exists tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapDegEqPowMulCard.lean#L181-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapDegEqPowMulCard.lean#L181-L230

import Mathlib
import Definitions.hex_86.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPdivGroupForPoint
import Definitions.hex_db.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MapDegreeEqExpCharPowMulCardKernel
import Definitions.hex_ed.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsPullbackPow
import Definitions.hex_98.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankSecPullSandwich
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
import Definitions.hex_8e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapDegEqPowMulCard
import Theorems.hex_6b.hex_a1.Thm_GlobalTheory_RaynaudPDiv_exists_tower
import Theorems.hex_92.hex_94.Thm_GlobalTheory_TateSeq_exists_tower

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

theorem GlobalTheory.SemiAbelianTower.exists_tower : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] (A : Over (Sp O)) [GrpObj A], IsSemiAbelian A → (∀ N, 1 ≤ N → IsFinite (torsion A N).hom ∧ Flat (torsion A N).hom) → ∃ G : PDivGroup p O, Nonempty (G.TorsionTower A) := by sorry
