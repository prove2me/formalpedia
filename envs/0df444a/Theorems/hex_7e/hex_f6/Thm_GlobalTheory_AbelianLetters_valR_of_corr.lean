-- Prove2me | Theorems.hex_7e.hex_f6.Thm_GlobalTheory_AbelianLetters_valR_of_corr
-- name    : GlobalTheory.AbelianLetters.valR_of_corr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:09:35.532167+00:00
-- url     : https://prove2.me/theorems/7ef6d1d1-5c73-56fd-97dd-facf04416890
-- title:
--   Abelian Letters: val R of corr
-- statement:
--   The Abelian Letters construction uses the val R of corr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TopLeWchartNsmul.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TopLeWchartNsmul.lean#L21-L26

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AbelianLetters
variable {A : Type} [CommRing A] {X Y : Scheme.{0}}
variable {L : LB X} {K : Type} [Fintype K] {ε : K → ℤ}

theorem GlobalTheory.AbelianLetters.valR_of_corr (hL : L.IsLB) {φ φ' : K → (Y ⟶ X)} (e : φ = φ') {t : LB.Gen (LB.LinComb L φ ε)}
    {t' : LB.Gen (LB.LinComb L φ' ε)} (ht : t.IsGen) (ht' : t'.IsGen) (h : LB.Gen.Corr L φ ε φ' ε t t')
    (x : Sp A ⟶ Y) (j : K → L.ι) :
    valR x (LB.wchart L φ j) (t.s j).val = valR x (LB.wchart L φ' j) (t'.s j).val := by sorry
