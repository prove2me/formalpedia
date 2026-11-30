-- Prove2me | Theorems.hex_9a.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_LatModel_isChartOf_lineBundle
-- name    : GlobalTheory.CompanionTheory.Ar.LatModel.isChartOf_lineBundle
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:48:20.080329+00:00
-- url     : https://prove2.me/theorems/9aad8940-4ad3-4cfb-b31d-cf7083f38554
-- title:
--   Lat Model: is Chart Of line Bundle
-- statement:
--   The Lat Model construction uses the is Chart Of line Bundle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsChartOfLineBundle.lean#L132-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsChartOfLineBundle.lean#L132-L155

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatModel
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {K : Type} [Fintype K] {ι : K → Type}

theorem GlobalTheory.CompanionTheory.Ar.LatModel.isChartOf_lineBundle {o : Type} [CommRing o] [Algebra o Ω] {y : (Σ k, ι k) → Ω}
    (hT : CoordTie o ξ (seg y)) (d : ℕ) {L : Lat ξ Ω} (hL : L.IsDegOn Set.univ y (fun _ => d) 1) :
    L.IsChartOf (seg y) (ReciprocityTheory.ChartRestriction.G.Geo.lineBundle o (seg y) d).lat := by sorry
