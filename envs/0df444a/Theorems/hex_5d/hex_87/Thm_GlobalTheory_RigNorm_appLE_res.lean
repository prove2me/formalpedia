-- Prove2me | Theorems.hex_5d.hex_87.Thm_GlobalTheory_RigNorm_appLE_res
-- name    : GlobalTheory.RigNorm.appLE_res
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:06:51.217881+00:00
-- url     : https://prove2.me/theorems/5d870f90-4ed3-5d76-a3da-b03a6566a852
-- title:
--   Rig Norm: app LE res
-- statement:
--   The Rig Norm construction uses the app LE res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRescaledLineBundlePowerIsoGenerator.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRescaledLineBundlePowerIsoGenerator.lean#L51-L55

import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRescaledLineBundlePowerIsoGenerator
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
open GlobalTheory GlobalTheory.RigNorm
open Opposite TopologicalSpace

theorem GlobalTheory.RigNorm.appLE_res {X Y : Scheme.{0}} (h : X ⟶ Y) {U U' : Y.Opens} {V : X.Opens} (e : V ≤ h ⁻¹ᵁ U)
    (hU : U ≤ U') (x : Γ(Y, U')) :
    (h.appLE U V e).hom ((Y.presheaf.map (homOfLE hU).op).hom x) =
      (h.appLE U' V (e.trans fun _ hy => hU hy)).hom x := by sorry
