-- Prove2me | Theorems.hex_b0.hex_4c.Thm_GlobalTheory_HomFixMat_appLE_res_pull
-- name    : GlobalTheory.HomFixMat.appLE_res_pull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:53:01.446451+00:00
-- url     : https://prove2.me/theorems/b04cdc50-7b82-4b53-b608-a54c0deac12c
-- title:
--   Hom Fix Mat: app LE res pull
-- statement:
--   The Hom Fix Mat construction uses the app LE res pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundlePowerPullbackSectionPullback.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundlePowerPullbackSectionPullback.lean#L12-L19

import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
import Definitions.hex_1a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundlePowerPullbackSectionPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat
noncomputable section
open GlobalTheory GlobalTheory.HomFixMat

theorem GlobalTheory.HomFixMat.appLE_res_pull {X Y Z : Scheme.{0}} (φ : Y ⟶ Z) (h : X ⟶ Y) (U : Z.Opens) (V : Y.Opens) (W : X.Opens)
    (e₁ : V ≤ φ ⁻¹ᵁ U) (e₂ : W ≤ h ⁻¹ᵁ V) (e₃ : W ≤ (h ≫ φ) ⁻¹ᵁ U) (u : Γ(Z, U)) :
    (h.appLE V W e₂).hom ((Y.presheaf.map (homOfLE e₁).op).hom ((φ.app U).hom u)) =
      (X.presheaf.map (homOfLE e₃).op).hom (((h ≫ φ).app U).hom u) := by sorry
