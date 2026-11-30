-- Prove2me | Theorems.hex_d9.hex_a2.Thm_P2M_LateralTheory_E_ResBijPf_res_comp__a1be63435336
-- name    : P2M_LateralTheory_E_ResBijPf_res_comp__a1be63435336
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:58.828277+00:00
-- url     : https://prove2.me/theorems/d9a2df63-2ae1-5f18-b01a-aeee1a524bd7
-- title:
--   P2 M Lateral Theory E Res Bij Pf res comp  a1be63435336: P2 M Lateral Theory E Res Bij Pf res comp  a1be63435336
-- statement:
--   The P2 M Lateral Theory E Res Bij Pf res comp  a1be63435336 construction uses the P2 M Lateral Theory E Res Bij Pf res comp  a1be63435336 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResBijPf.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResBijPf.lean#L12-L14

import Definitions.hex_53.hex_44.Def_Development_EtaleCohomology_EtaleSheaves_HZeroPf
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_97.hex_f8.Def_Development_EtaleCohomology_EtaleSheaves_ResBijPf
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
open LateralTheory LateralTheory.E LateralTheory.E.ResBijPf

theorem P2M_LateralTheory_E_ResBijPf_res_comp__a1be63435336 {R : Type} [CommRing R] {F : Shv R} {W V U : Scheme.{0}} (g : W ⟶ V) (h : V ⟶ U) (x : Sec F U) :
    Sec.res (g ≫ h) x = Sec.res g (Sec.res h x) := by sorry

alias «LateralTheory».«E».«ResBijPf».«res_comp'» := P2M_LateralTheory_E_ResBijPf_res_comp__a1be63435336
