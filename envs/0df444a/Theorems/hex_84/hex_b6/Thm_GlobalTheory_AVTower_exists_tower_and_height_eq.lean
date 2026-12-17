-- Prove2me | Theorems.hex_84.hex_b6.Thm_GlobalTheory_AVTower_exists_tower_and_height_eq
-- name    : GlobalTheory.AVTower.exists_tower_and_height_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:57:28.535881+00:00
-- url     : https://prove2.me/theorems/84b68ac1-c94a-55e8-bde4-d35a7e050d70
-- title:
--   AVTower: exists tower and height eq
-- statement:
--   The AVTower construction uses the exists tower and height eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionTowerAndHeightEqTwoDim.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionTowerAndHeightEqTwoDim.lean#L79-L84

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_8e.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FrobFieldExists
import Definitions.hex_bd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullbackBaseChange
import Definitions.hex_1b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfBijectiveAffinePts
import Definitions.hex_db.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIntCastSmulIsogenyDegree
import Definitions.hex_72.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyFlatFinrank
import Definitions.hex_d3.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionTowerAndHeightEqTwoDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.AV GlobalTheory.AV.AbVar
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi (mulN)
open GlobalTheory GlobalTheory.AVTower

theorem GlobalTheory.AVTower.exists_tower_and_height_eq : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (A : AbVar k),
    (∃ G : PDivGroup p k, Nonempty (G.TorsionTower A.X)) ∧
      ∀ (G : PDivGroup p k) (t : G.TorsionTower A.X), G.height = 2 * A.dim := by sorry
