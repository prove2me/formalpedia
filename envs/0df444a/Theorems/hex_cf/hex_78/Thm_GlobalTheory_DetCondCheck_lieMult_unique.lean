-- Prove2me | Theorems.hex_cf.hex_78.Thm_GlobalTheory_DetCondCheck_lieMult_unique
-- name    : GlobalTheory.DetCondCheck.lieMult_unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:28:08.164477+00:00
-- url     : https://prove2.me/theorems/cf784d25-2e92-5c64-98e1-d12be1e3322c
-- title:
--   Det Cond Check: lie Mult unique
-- statement:
--   The Det Cond Check construction uses the lie Mult unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/ModuliSurvey/DetCondOfNotIsSquare.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/ModuliSurvey/DetCondOfNotIsSquare.lean#L17-L22

import Mathlib
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DetCondOfNotIsSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DetCondCheck

theorem GlobalTheory.DetCondCheck.lieMult_unique {k O : Type} [Field k] [CommRing O] {G : Over (Sp k)} [GrpObj G]
    [IsCommMonObj G] (a : OAct O G) (τ : O →+* k) {n m : ℕ}
    (hn : LieMult a (𝟙 _) τ n) (hm : LieMult a (𝟙 _) τ m) : n = m := by sorry
