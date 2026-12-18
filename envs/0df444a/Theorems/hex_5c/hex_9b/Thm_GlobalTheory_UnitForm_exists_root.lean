-- Prove2me | Theorems.hex_5c.hex_9b.Thm_GlobalTheory_UnitForm_exists_root
-- name    : GlobalTheory.UnitForm.exists_root
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T00:31:53.356956+00:00
-- url     : https://prove2.me/theorems/5c9b6d26-8c93-503c-92f0-3dc903c75032
-- title:
--   Unit Form: exists root
-- statement:
--   The Unit Form construction uses the exists root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitCoordsBalancedSymmetricRoots.lean#L42-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitCoordsBalancedSymmetricRoots.lean#L42-L66

import Mathlib
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_15.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitCoordsBalancedSymmetricRoots
import Theorems.hex_e2.hex_62.Thm_GlobalTheory_CovTop_Inhab_exists_root
import Theorems.hex_9f.hex_ae.Thm_GlobalTheory_Ex_Specialise_exists_root
import Theorems.hex_5e.hex_42.Thm_GlobalTheory_IntDiv_exists_root
import Theorems.hex_71.hex_4c.Thm_GlobalTheory_IntegralJets_exists_root
import Theorems.hex_82.hex_8b.Thm_GlobalTheory_SplitLevel_exists_root
import Theorems.hex_6d.hex_30.Thm_GlobalTheory_TameKummer_exists_root
import Theorems.hex_09.hex_69.Thm_GlobalTheory_TorsCoord_exists_root
import Theorems.hex_17.hex_8b.Thm_GlobalTheory_TwistTranslate_exists_root
import Theorems.hex_da.hex_5e.Thm_ReciprocityTheory_PGsh_exists_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnitForm

theorem GlobalTheory.UnitForm.exists_root {V : Type} [CommRing V] [IsLocalRing V] [IsAdicComplete (maximalIdeal V) V]
    [IsAlgClosed (ResidueField V)] {n : ℕ} (hn : IsUnit (n : V)) (u : Vˣ) :
    ∃ v : Vˣ, v ^ n = u := by sorry
