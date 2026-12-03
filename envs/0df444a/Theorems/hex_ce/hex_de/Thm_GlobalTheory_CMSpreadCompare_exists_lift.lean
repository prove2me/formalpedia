-- Prove2me | Theorems.hex_ce.hex_de.Thm_GlobalTheory_CMSpreadCompare_exists_lift
-- name    : GlobalTheory.CMSpreadCompare.exists_lift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:12:42.172302+00:00
-- url     : https://prove2.me/theorems/cede2a01-f112-4e1e-8702-5f9d8d57103c
-- title:
--   CMSpread Compare: exists lift
-- statement:
--   The CMSpread Compare construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsAlgFamilyIff.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsAlgFamilyIff.lean#L43-L45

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

theorem GlobalTheory.CMSpreadCompare.exists_lift {A : Over (Sp k)} (φ : curveOver A a y ⟶ T.G) :
    ∃ φ' : (Over.pullback (spMap a)).obj A ⟶ t.G, φ'.left ≫ m.φ = φ.left := by sorry
