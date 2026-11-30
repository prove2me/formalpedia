-- Prove2me | Theorems.hex_4b.hex_a6.Thm_PositivityTheory_JLift_redIsMor
-- name    : PositivityTheory.JLift.redIsMor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:30:05.47613+00:00
-- url     : https://prove2.me/theorems/4ba6535b-ea9c-57bf-99e7-c5b0c73bd1ab
-- title:
--   JLift: red Is Mor
-- statement:
--   The JLift construction uses the red Is Mor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/SquareIdealLifts/IsSqIdeal.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/SquareIdealLifts/IsSqIdeal.lean#L65-L67

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_3f.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianLifting_02f7672a419648e7
import Definitions.hex_68.hex_9a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIdealLifts_IsSqIdeal
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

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
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open PositivityTheory PositivityTheory.JLift
variable {R : Type} [CommRing R] {I : Ideal R} {X₀ : Scheme.{0}}
variable {κ : DividedPowers I} {s₀ : X₀ ⟶ Sp R} {X : Over (Sp R)} {i : X₀ ⟶ X.left}

theorem PositivityTheory.JLift.redIsMor (κ : DividedPowers I) (w : i ≫ X.hom = s₀) :
    IsMor (dp0 R) (X.hom ≫ 𝟙 _) κ s₀ (RingHom.id R) i := by sorry
