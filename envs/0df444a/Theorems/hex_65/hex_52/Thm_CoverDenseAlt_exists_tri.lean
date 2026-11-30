-- Prove2me | Theorems.hex_65.hex_52.Thm_CoverDenseAlt_exists_tri
-- name    : CoverDenseAlt.exists_tri
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:22:57.5616+00:00
-- url     : https://prove2.me/theorems/65524858-a71a-41eb-b23e-9bb23311c33f
-- title:
--   Cover Dense Alt: exists tri
-- statement:
--   The Cover Dense Alt construction uses the exists tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/TopLePreimageOfEpsFibreSndComp.lean#L126-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/TopLePreimageOfEpsFibreSndComp.lean#L126-L155

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_3c.hex_20.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_TopLePreimageOfEpsFibreSndComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CoverDenseAlt
variable {Z : Scheme.{0}} {A A' : Type} [CommRing A] [CommRing A']
variable (J : Ideal A)

theorem CoverDenseAlt.exists_tri (hJ : J ^ 2 = ⊥) (x o y : Sp A ⟶ Z) {W : Z.Opens} (hW : IsAffineOpen W) (ho : ⊤ ≤ o ⁻¹ᵁ W)
    (hx : spMap (Ideal.Quotient.mk J) ≫ x = spMap (Ideal.Quotient.mk J) ≫ o)
    (hy : spMap (Ideal.Quotient.mk J) ≫ y = spMap (Ideal.Quotient.mk J) ≫ o) :
    ∃ z : Sp (Tri J) ⟶ Z, spMap (p1 J) ≫ z = x ∧ spMap (p2 J) ≫ z = o ∧ spMap (p3 J) ≫ z = y ∧
      (y = o → spMap (mal J hJ) ≫ z = x) ∧ (x = o → spMap (mal J hJ) ≫ z = y) := by sorry
