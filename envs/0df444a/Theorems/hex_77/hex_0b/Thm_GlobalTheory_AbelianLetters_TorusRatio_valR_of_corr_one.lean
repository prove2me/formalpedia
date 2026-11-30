-- Prove2me | Theorems.hex_77.hex_0b.Thm_GlobalTheory_AbelianLetters_TorusRatio_valR_of_corr_one
-- name    : GlobalTheory.AbelianLetters.TorusRatio.valR_of_corr_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:09:29.128424+00:00
-- url     : https://prove2.me/theorems/770bd678-b8d7-5767-a6d5-569f469b6b97
-- title:
--   Torus Ratio: val R of corr one
-- statement:
--   The Torus Ratio construction uses the val R of corr one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorusCoordinateRatioEqTorusCoordOverOrigin.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorusCoordinateRatioEqTorusCoordOverOrigin.lean#L11-L22

import Mathlib
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
import Definitions.hex_ec.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusCoordinateRatioEqTorusCoordOverOrigin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor CategoryTheory.MonObj GlobalTheory.AbelianLetters
open GlobalTheory GlobalTheory.AbelianLetters GlobalTheory.AbelianLetters.TorusRatio

theorem GlobalTheory.AbelianLetters.TorusRatio.valR_of_corr_one {A : Type} [CommRing A] {X Y : Scheme.{0}} {L : LB X} {K : Type} [Fintype K] {ε : K → ℤ}
    {φ : K → (Y ⟶ X)} {t : LB.Gen (LB.LinComb L φ ε)} (h : LB.Gen.Corr L _ _ _ _ t (LB.oneGen L))
    (x : Sp A ⟶ Y) (j : K → L.ι) (hj : LB.Coh L φ j) (hx : ⊤ ≤ x ⁻¹ᵁ LB.wchart L φ j) :
    valR x (LB.wchart L φ j) (t.s j).val = 1 := by sorry
