-- Prove2me | Theorems.hex_54.hex_39.Thm_CoverDenseAlt_val_comp
-- name    : CoverDenseAlt.val_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:24:42.730164+00:00
-- url     : https://prove2.me/theorems/54395f13-42fc-4201-99c5-fe776e24a147
-- title:
--   Cover Dense Alt: val comp
-- statement:
--   The Cover Dense Alt construction uses the val comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/TopLePreimageOfEpsFibreSndComp.lean#L22-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/TopLePreimageOfEpsFibreSndComp.lean#L22-L34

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

theorem CoverDenseAlt.val_comp (φ : A →+* A') (z : Sp A ⟶ Z) (V : Z.Opens) (h : ⊤ ≤ z ⁻¹ᵁ V) {z' : Sp A' ⟶ Z}
    (e : z' = spMap φ ≫ z) (h' : ⊤ ≤ z' ⁻¹ᵁ V) (s : Γ(Z, V)) :
    val z' V h' s = φ (val z V h s) := by sorry
