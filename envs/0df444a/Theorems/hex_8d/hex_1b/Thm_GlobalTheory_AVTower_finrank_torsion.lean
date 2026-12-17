-- Prove2me | Theorems.hex_8d.hex_1b.Thm_GlobalTheory_AVTower_finrank_torsion
-- name    : GlobalTheory.AVTower.finrank_torsion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:13:41.584358+00:00
-- url     : https://prove2.me/theorems/8d1b8c3f-1e7b-59dd-b751-3a1c2fb1695a
-- title:
--   AVTower: finrank torsion
-- statement:
--   The AVTower construction uses the finrank torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionTowerAndHeightEqTwoDim.lean#L21-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionTowerAndHeightEqTwoDim.lean#L21-L34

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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_94.hex_28.Thm_GlobalTheory_RaynaudPDiv_finrank_torsion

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

theorem GlobalTheory.AVTower.finrank_torsion {k : Type} [Field k] (A : AbVar k) {N : ℕ} (hN : N ≠ 0)
    {S : Type} [CommRing S] [Algebra k S] [Module.Finite k S] (y : SpAlg k S ⟶ A.X)
    (h : IsPullback y.left (spMap (algebraMap k S)) (mulN A.X N).left η[A.X].left) :
    Module.finrank k S = N ^ (2 * A.dim) := by sorry
