-- Prove2me | Theorems.hex_a8.hex_94.Thm_GlobalTheory_QkPullDirect_gm_of_corr
-- name    : GlobalTheory.QkPullDirect.gm_of_corr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:25:50.197977+00:00
-- url     : https://prove2.me/theorems/a894adb8-cd03-5f03-be93-50d04fc9d5cd
-- title:
--   Qk Pull Direct: gm of corr
-- statement:
--   The Qk Pull Direct construction uses the gm of corr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsPullQkIffFractionMap.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsPullQkIffFractionMap.lean#L18-L33

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_b7.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsPullQkIffFractionMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QkPullDirect
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.TorusExt GlobalTheory.ArcPull GlobalTheory.IndefiniteRowSideFullHecke.SectionsThroughEpsilonPoints
open scoped CategoryTheory.Obj
variable {X X' Y Y' Y'' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {K : Type} [Fintype K]

theorem GlobalTheory.QkPullDirect.gm_of_corr (hL : L.IsLB) {φ : K → (Y ⟶ X)} {φ' : K → (Y' ⟶ X)} {ε : K → ℤ} {h : Y' ⟶ Y}
    (hφ : ∀ k, φ' k = h ≫ φ k) {t : LB.Gen (LB.LinComb L φ ε)} {t' : LB.Gen (LB.LinComb L φ' ε)} (ht : t.IsGen)
    (ht' : t'.IsGen) (H : LB.Gen.Corr L φ' ε (fun k => h ≫ φ k) ε t' (LB.pullGen L φ ε t h)) {Z : Scheme.{0}}
    (r : Z ⟶ Y') (z : Z) (p : K → L.ι) (hp : ∀ k, φ' k (r z) ∈ L.U (p k)) :
    gm r z (LB.wchart L φ' p) (t'.s p) = gm (r ≫ h) z (LB.wchart L φ p) (t.s p) := by sorry
