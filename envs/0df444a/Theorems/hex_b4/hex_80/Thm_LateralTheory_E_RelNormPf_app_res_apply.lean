-- Prove2me | Theorems.hex_b4.hex_80.Thm_LateralTheory_E_RelNormPf_app_res_apply
-- name    : LateralTheory.E.RelNormPf.app_res_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:55:11.144966+00:00
-- url     : https://prove2.me/theorems/b480dc55-7710-5dc0-a148-d753c8c059fe
-- title:
--   Rel Norm Pf: app res apply
-- statement:
--   The Rel Norm Pf construction uses the app res apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelNormPfGlue.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelNormPfGlue.lean#L11-L14

import Definitions.hex_d9.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_SteinPf
import Definitions.hex_fe.hex_40.Def_Development_EtaleCohomology_EtaleSheaves_RelNormPfGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.RelNormPf

theorem LateralTheory.E.RelNormPf.app_res_apply {X T : Scheme.{0}} (c : X ⟶ T) {W V : T.Opens} (h : W ⟶ V) (a : Γ(T, V)) :
    c.app W (T.presheaf.map h.op a) =
      X.presheaf.map (homOfLE (c.preimage_mono h.le)).op (c.app V a) := by sorry
