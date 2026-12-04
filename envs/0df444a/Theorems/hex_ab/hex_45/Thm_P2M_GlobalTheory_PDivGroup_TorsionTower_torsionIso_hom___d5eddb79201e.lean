-- Prove2me | Theorems.hex_ab.hex_45.Thm_P2M_GlobalTheory_PDivGroup_TorsionTower_torsionIso_hom___d5eddb79201e
-- name    : P2M_GlobalTheory_PDivGroup_TorsionTower_torsionIso_hom___d5eddb79201e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:34:46.59818+00:00
-- url     : https://prove2.me/theorems/ab45cc7b-116e-5d0f-a463-d4fbe6b6d3a6
-- title:
--   P2 M Global Theory PDiv Group Torsion Tower torsion Iso hom   d5eddb79201e: P2 M Global Theory PDiv Group Torsion Tower torsion Iso hom   d5eddb79201e
-- statement:
--   The P2 M Global Theory PDiv Group Torsion Tower torsion Iso hom   d5eddb79201e construction uses the P2 M Global Theory PDiv Group Torsion Tower torsion Iso hom   d5eddb79201e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoOfBijectiveAffinePts.lean#L156-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoOfBijectiveAffinePts.lean#L156-L158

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

theorem P2M_GlobalTheory_PDivGroup_TorsionTower_torsionIso_hom___d5eddb79201e (n : ℕ) :
    (t.torsionIso n).hom ≫ torsion.ι A (p ^ n) = t.y n := by sorry

alias «GlobalTheory».«PDivGroup».«TorsionTower».«torsionIso_hom_ι» := P2M_GlobalTheory_PDivGroup_TorsionTower_torsionIso_hom___d5eddb79201e
