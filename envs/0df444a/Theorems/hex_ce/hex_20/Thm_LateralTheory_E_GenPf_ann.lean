-- Prove2me | Theorems.hex_ce.hex_20.Thm_LateralTheory_E_GenPf_ann
-- name    : LateralTheory.E.GenPf.ann
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:26:41.321413+00:00
-- url     : https://prove2.me/theorems/ce204790-eb62-57fc-a60c-0f3c214a2c51
-- title:
--   Gen Pf: ann
-- statement:
--   The Gen Pf construction uses the ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResSmulGen.lean#L70-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResSmulGen.lean#L70-L89

import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Definitions.hex_75.hex_36.Def_Development_EtaleCohomology_EtaleSheaves_ResSmulGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.MulPf LateralTheory.E.TwistTrivial
open LateralTheory LateralTheory.E LateralTheory.E.GenPf

theorem LateralTheory.E.GenPf.ann {q : ℕ} (j l : ℤ) {X : Scheme.{0}} (ζ : Prim q Γ(X, ⊤)) (c : ULift.{1} (ZMod q))
    (h : c • twGen j ζ = 0) : c • twGen l ζ = 0 := by sorry
