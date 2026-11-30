-- Prove2me | Theorems.hex_cc.hex_65.Thm_GlobalTheory_T_lineBundleOnOpen_pull_comp_iso
-- name    : GlobalTheory.T.lineBundleOnOpen_pull_comp_iso
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:27:56.636543+00:00
-- url     : https://prove2.me/theorems/cc656d4f-37a2-5b4a-b0f7-5b661302d89a
-- title:
--   T: line Bundle On Open pull comp iso
-- statement:
--   The T construction uses the line Bundle On Open pull comp iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleOnOpenPullCompIsoStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleOnOpenPullCompIsoStatement.lean#L9-L10

import Mathlib
import Definitions.hex_71.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleOnOpenPullCompIso
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_4f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleOnOpenPullCompIsoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.PicGlue Opposite
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lineBundleOnOpen_pull_comp_iso : ∀ (X Z Z' : Scheme.{0}) (W : X.Opens) (L : LB X) (r : Z ⟶ X) (s : Z' ⟶ Z), IsOn W L → (∀ z, r z ∈ W) → LBIso ((L.pull r).pull s) (L.pull (s ≫ r)) := by sorry
