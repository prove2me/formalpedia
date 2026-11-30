-- Prove2me | Theorems.hex_91.hex_db.Thm_CoverDenseAlt_val_ext
-- name    : CoverDenseAlt.val_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:23:13.33874+00:00
-- url     : https://prove2.me/theorems/91db2b00-73e8-4d20-9e00-1b9255800f73
-- title:
--   Cover Dense Alt: val ext
-- statement:
--   The Cover Dense Alt construction uses the val ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/TopLePreimageOfEpsFibreSndComp.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/TopLePreimageOfEpsFibreSndComp.lean#L44-L46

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

theorem CoverDenseAlt.val_ext {z z' : Sp A ⟶ Z} {U : Z.Opens} (hU : IsAffineOpen U) (h : ⊤ ≤ z ⁻¹ᵁ U)
    (h' : ⊤ ≤ z' ⁻¹ᵁ U) (e : ∀ s, val z U h s = val z' U h' s) : z = z' := by sorry
