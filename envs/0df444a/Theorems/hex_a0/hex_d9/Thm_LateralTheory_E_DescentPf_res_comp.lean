-- Prove2me | Theorems.hex_a0.hex_d9.Thm_LateralTheory_E_DescentPf_res_comp
-- name    : LateralTheory.E.DescentPf.res_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:29:17.636581+00:00
-- url     : https://prove2.me/theorems/a0d976f0-95dc-566f-934c-ef29f357538f
-- title:
--   Descent Pf: res comp
-- statement:
--   The Descent Pf construction uses the res comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DescentPf.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DescentPf.lean#L8-L10

import Definitions.hex_1c.hex_97.Def_Development_EtaleCohomology_EtaleSheaves_LCSurjPf
import Definitions.hex_33.hex_32.Def_Development_EtaleCohomology_EtaleSheaves_DescentPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.DescentPf

theorem LateralTheory.E.DescentPf.res_comp {R : Type} [CommRing R] {F : Shv R} {W V U : Scheme.{0}} (h : W ⟶ V) (g : V ⟶ U) (x : Sec F U) :
    Sec.res (h ≫ g) x = Sec.res h (Sec.res g x) := by sorry
