-- Prove2me | Theorems.hex_4d.hex_5b.Thm_GlobalTheory_HomFixMat_appLE_restrict
-- name    : GlobalTheory.HomFixMat.appLE_restrict
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:20:20.704975+00:00
-- url     : https://prove2.me/theorems/4d5bfce6-dabf-4906-83a5-8966aa42cb4d
-- title:
--   Hom Fix Mat: app LE restrict
-- statement:
--   The Hom Fix Mat construction uses the app LE restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundlePowerPullbackSectionPullback.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundlePowerPullbackSectionPullback.lean#L21-L27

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

theorem GlobalTheory.HomFixMat.appLE_restrict {X Y : Scheme.{0}} (h : X ⟶ Y) (V V' : Y.Opens) (W W' : X.Opens) (eV : V' ≤ V)
    (eW : W' ≤ W) (e : W ≤ h ⁻¹ᵁ V) (e' : W' ≤ h ⁻¹ᵁ V') (x : Γ(Y, V)) :
    (X.presheaf.map (homOfLE eW).op).hom ((h.appLE V W e).hom x) =
      (h.appLE V' W' e').hom ((Y.presheaf.map (homOfLE eV).op).hom x) := by sorry
