-- Prove2me | Theorems.hex_4d.hex_c4.Thm_GlobalTheory_PDivGroup_TorsionTower_torsionIso_inv_y
-- name    : GlobalTheory.PDivGroup.TorsionTower.torsionIso_inv_y
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:06:21.86514+00:00
-- url     : https://prove2.me/theorems/4dc44dcb-536b-5743-96ae-df4734888514
-- title:
--   Torsion Tower: torsion Iso inv y
-- statement:
--   The Torsion Tower construction uses the torsion Iso inv y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoOfBijectiveAffinePts.lean#L160-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoOfBijectiveAffinePts.lean#L160-L162

import Mathlib
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_1b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfBijectiveAffinePts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent)
open ReciprocityTheory.ChartRestriction.G.Semi (mulN)
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.PDivGroup GlobalTheory.PDivGroup.TorsionTower
open PDiv ReciprocityTheory.ChartRestriction.G.Semi
variable {p : ℕ} {O : Type} [CommRing O] {G : PDivGroup p O} {A : Over (Sp O)} [GrpObj A]
  (t : G.TorsionTower A)

theorem GlobalTheory.PDivGroup.TorsionTower.torsionIso_inv_y (n : ℕ) :
    (t.torsionIso n).inv ≫ t.y n = torsion.ι A (p ^ n) := by sorry
