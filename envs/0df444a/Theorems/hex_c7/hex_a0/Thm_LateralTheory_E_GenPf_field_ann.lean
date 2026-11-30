-- Prove2me | Theorems.hex_c7.hex_a0.Thm_LateralTheory_E_GenPf_field_ann
-- name    : LateralTheory.E.GenPf.field_ann
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:28:46.85622+00:00
-- url     : https://prove2.me/theorems/c7a00776-a152-5031-a843-6f9c82952631
-- title:
--   Gen Pf: field ann
-- statement:
--   The Gen Pf construction uses the field ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResSmulGen.lean#L33-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResSmulGen.lean#L33-L60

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

theorem LateralTheory.E.GenPf.field_ann {q : ℕ} (j : ℤ) {K : Type} [Field K] (ζ : Prim q K) (c : ULift.{1} (ZMod q))
    (h : Finsupp.single ζ c ∈ twRel q j K) : c = 0 := by sorry
