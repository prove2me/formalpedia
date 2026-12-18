-- Prove2me | Theorems.hex_b5.hex_e4.Thm_GlobalTheory_GroupBplus_Aff_MemLoc_range_subset_of_residue
-- name    : GlobalTheory.GroupBplus.Aff.MemLoc.range_subset_of_residue
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:40:50.269296+00:00
-- url     : https://prove2.me/theorems/b5e4ab90-a2ed-5a2d-aefe-320bc6bd689e
-- title:
--   Mem Loc: range subset of residue
-- statement:
--   The Mem Loc construction uses the range subset of residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartOfResidueEqOne.lean#L39-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartOfResidueEqOne.lean#L39-L53

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_d7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfResidueEqOne
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.MemLoc
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {N : ℕ}

theorem GlobalTheory.GroupBplus.Aff.MemLoc.range_subset_of_residue (W : G.left.Opens) (A : Type) [CommRing A] [IsLocalRing A] [Algebra R A]
    (z : Tors G N A)
    (h : Set.range (torsMap (IsScalarTower.toAlgHom R A (IsLocalRing.ResidueField A)) z).1.left ⊆ W) :
    Set.range z.1.left ⊆ W := by sorry
