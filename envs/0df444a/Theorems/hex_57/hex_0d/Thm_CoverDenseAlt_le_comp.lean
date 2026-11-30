-- Prove2me | Theorems.hex_57.hex_0d.Thm_CoverDenseAlt_le_comp
-- name    : CoverDenseAlt.le_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:24:29.770839+00:00
-- url     : https://prove2.me/theorems/570d14f4-f2d9-4cf3-baf8-547cfb8cd942
-- title:
--   Cover Dense Alt: le comp
-- statement:
--   The Cover Dense Alt construction uses the le comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/TopLePreimageOfEpsFibreSndComp.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/TopLePreimageOfEpsFibreSndComp.lean#L19-L20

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

theorem CoverDenseAlt.le_comp (φ : A →+* A') {z : Sp A ⟶ Z} {V : Z.Opens} (h : ⊤ ≤ z ⁻¹ᵁ V) :
    ⊤ ≤ (spMap φ ≫ z) ⁻¹ᵁ V := by sorry
