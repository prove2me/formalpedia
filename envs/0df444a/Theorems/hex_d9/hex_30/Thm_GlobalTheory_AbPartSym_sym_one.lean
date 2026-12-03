-- Prove2me | Theorems.hex_d9.hex_30.Thm_GlobalTheory_AbPartSym_sym_one
-- name    : GlobalTheory.AbPartSym.sym_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:00:01.063358+00:00
-- url     : https://prove2.me/theorems/d9309284-87f7-5eb2-b582-af1051f54e80
-- title:
--   Ab Part Sym: sym one
-- statement:
--   The Ab Part Sym construction uses the sym one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/AbelianPartIsoCarriesSymmetryValues.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/AbelianPartIsoCarriesSymmetryValues.lean#L46-L48

import Mathlib
import Definitions.hex_b1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsFib
import Definitions.hex_d8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_3e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartIsoCarriesSymmetryValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.Ex.AbPartIso
noncomputable section
open GlobalTheory GlobalTheory.AbPartSym
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R}

theorem GlobalTheory.AbPartSym.sym_one (D : DegPre R) {Z : Over (Sp R)} {z : Z.left} {J} (hJ : Good D.P.L z J) :
    val D.sym (1 : Z ⟶ D.P.A).left z J = 1 := by sorry
