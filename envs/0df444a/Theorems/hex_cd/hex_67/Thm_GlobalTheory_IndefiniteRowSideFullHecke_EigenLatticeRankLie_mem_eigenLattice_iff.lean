-- Prove2me | Theorems.hex_cd.hex_67.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EigenLatticeRankLie_mem_eigenLattice_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeRankLie.mem_eigenLattice_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:01:20.341629+00:00
-- url     : https://prove2.me/theorems/cd676245-7213-5e23-95f3-a6e1f31d8a02
-- title:
--   Eigen Lattice Rank Lie: mem eigen Lattice iff
-- statement:
--   The Eigen Lattice Rank Lie construction uses the mem eigen Lattice iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/EigenLatticeRankLie.lean#L33-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/EigenLatticeRankLie.lean#L33-L45

import Mathlib
import Definitions.hex_be.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LieEig
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_b0.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EigenLatticeRankLie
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeRankLie
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G] {n : ℕ}
  {x : ∀ m : ℕ, Chart.sp (R₀ := R) (Chart.JetR R (Fin n) m) ⟶ G}

theorem GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeRankLie.mem_eigenLattice_iff (hx : Chart.IsUnivChart G n x) {O : Type} [CommRing O] (act : OAct O G) (τ : O →+* R)
    (c : Fin n → R) :
    c ∈ eigenLattice hx act τ ↔ ∀ a, Chart.tvec (x := x) c ≫ act.act a =
      Chart.spMap (Chart.scaleD (τ a)) ≫ Chart.tvec (x := x) c := by sorry
