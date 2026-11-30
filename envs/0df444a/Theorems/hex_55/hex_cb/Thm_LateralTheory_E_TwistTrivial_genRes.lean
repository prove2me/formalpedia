-- Prove2me | Theorems.hex_55.hex_cb.Thm_LateralTheory_E_TwistTrivial_genRes
-- name    : LateralTheory.E.TwistTrivial.genRes
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:03:22.893251+00:00
-- url     : https://prove2.me/theorems/55cbf027-c393-573c-b601-bd56768c41f6
-- title:
--   Twist Trivial: gen Res
-- statement:
--   The Twist Trivial construction uses the gen Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwTrivPf.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwTrivPf.lean#L8-L18

import Definitions.hex_a0.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_LCIsoPf
import Definitions.hex_4e.hex_8a.Def_Development_EtaleCohomology_EtaleSheaves_TwTrivPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.TwistTrivial

theorem LateralTheory.E.TwistTrivial.genRes {q : ℕ} (i : ℤ) {V U : Scheme.{0}} (g : V ⟶ U) (ζ : Prim q Γ(U, ⊤)) :
    Sec.res g (twGen i ζ) = twGen i (ζ.map g.appTop.hom) := by sorry
