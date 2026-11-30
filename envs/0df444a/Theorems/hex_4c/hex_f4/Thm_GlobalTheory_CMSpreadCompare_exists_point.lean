-- Prove2me | Theorems.hex_4c.hex_f4.Thm_GlobalTheory_CMSpreadCompare_exists_point
-- name    : GlobalTheory.CMSpreadCompare.exists_point
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:24:01.225702+00:00
-- url     : https://prove2.me/theorems/4cf4f38c-b80e-4553-b3dc-d9ea58bf8025
-- title:
--   CMSpread Compare: exists point
-- statement:
--   The CMSpread Compare construction uses the exists point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsAlgFamilyIff.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsAlgFamilyIff.lean#L53-L55

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_5d.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CMUniformizationSpread
import Definitions.hex_7d.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsHomFamilyBaseChange
import Definitions.hex_89.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAlgFamilyIff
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CMSpreadCompare
open GlobalTheory.PureType GlobalTheory.IndefiniteRowSideFullHecke.CMUniformizationSpread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {k R : Type} [CommRing k] [CommRing R] {X : Scheme.{0}} {a : k →+* R} {y : Sp R ⟶ X}
  {T : SAB H X} {t : SAB H (Sp R)} (m : SABMap t T y)
variable {A : Over (Sp k)} {φ : curveOver A a y ⟶ T.G} {φ' : (Over.pullback (spMap a)).obj A ⟶ t.G}

theorem GlobalTheory.CMSpreadCompare.exists_point {Z : Scheme.{0}} {s : Z ⟶ Sp R} (p : Over.mk (s ≫ spMap a) ⟶ A) :
    ∃ x : Over.mk s ⟶ (Over.pullback (spMap a)).obj A, p.left = x.left ≫ pullback.fst A.hom (spMap a) := by sorry
