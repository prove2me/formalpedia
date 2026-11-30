-- Prove2me | Theorems.hex_d8.hex_3f.Thm_LateralTheory_E_RestrPf_pull_zero
-- name    : LateralTheory.E.RestrPf.pull_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:01:23.411097+00:00
-- url     : https://prove2.me/theorems/d83f7ae8-8c0f-5846-a1c2-cec0e538f088
-- title:
--   Restr Pf: pull zero
-- statement:
--   The Restr Pf construction uses the pull zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RestrPf.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RestrPf.lean#L9-L11

import Definitions.hex_aa.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Definitions.hex_f7.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_RestrPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.ContStepPf LateralTheory.E.StepKPf
open LateralTheory LateralTheory.E LateralTheory.E.RestrPf

theorem LateralTheory.E.RestrPf.pull_zero {q : ℕ} {n i : ℤ} {A B C : Scheme.{0}} (a : A ⟶ B) (b : B ⟶ C) (y : Ht q (sch.obj C) n i)
    (h : pull _ (sch.map b) _ _ y = 0) : pull _ (sch.map (a ≫ b)) _ _ y = 0 := by sorry
