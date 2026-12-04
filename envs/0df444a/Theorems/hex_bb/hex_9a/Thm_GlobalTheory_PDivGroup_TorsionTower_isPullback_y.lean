-- Prove2me | Theorems.hex_bb.hex_9a.Thm_GlobalTheory_PDivGroup_TorsionTower_isPullback_y
-- name    : GlobalTheory.PDivGroup.TorsionTower.isPullback_y
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T12:35:14.366311+00:00
-- url     : https://prove2.me/theorems/bb9adbb9-d349-5f3a-926a-44bc39ba9c4f
-- title:
--   Torsion Tower: is Pullback y
-- statement:
--   The Torsion Tower construction uses the is Pullback y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoOfBijectiveAffinePts.lean#L164-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoOfBijectiveAffinePts.lean#L164-L168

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

theorem GlobalTheory.PDivGroup.TorsionTower.isPullback_y : ∀ (p : ℕ) (O : Type) [CommRing O] (G : GlobalTheory.PDivGroup p O) (A : Over (Sp O))
    [GrpObj A] (t : G.TorsionTower A) (n : ℕ), IsPullback (t.y n) (toUnit _) (mulN A (p ^ n)) η[A] := by sorry
