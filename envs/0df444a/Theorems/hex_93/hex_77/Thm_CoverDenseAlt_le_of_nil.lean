-- Prove2me | Theorems.hex_93.hex_77.Thm_CoverDenseAlt_le_of_nil
-- name    : CoverDenseAlt.le_of_nil
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:25:27.214412+00:00
-- url     : https://prove2.me/theorems/93774911-72cb-432c-bb59-246fbf457023
-- title:
--   Cover Dense Alt: le of nil
-- statement:
--   The Cover Dense Alt construction uses the le of nil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/TopLePreimageOfEpsFibreSndComp.lean#L48-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/TopLePreimageOfEpsFibreSndComp.lean#L48-L57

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

theorem CoverDenseAlt.le_of_nil (φ : A →+* A') (hs : Function.Surjective φ) (hn : ∀ a, φ a = 0 → IsNilpotent a)
    {z : Sp A ⟶ Z} {V : Z.Opens} (h : ⊤ ≤ (spMap φ ≫ z) ⁻¹ᵁ V) : ⊤ ≤ z ⁻¹ᵁ V := by sorry
