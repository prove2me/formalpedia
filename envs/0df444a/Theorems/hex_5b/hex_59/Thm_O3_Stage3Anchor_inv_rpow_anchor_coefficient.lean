-- Prove2me | Theorems.hex_5b.hex_59.Thm_O3_Stage3Anchor_inv_rpow_anchor_coefficient
-- name    : O3.Stage3Anchor.inv_rpow_anchor_coefficient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:26:14.002811+00:00
-- url     : https://prove2.me/theorems/5b595830-33f9-45c7-86dc-cccea02b4f9e
-- title:
--   Stage3 Anchor: inv rpow anchor coefficient
-- statement:
--   The Stage3 Anchor construction uses the inv rpow anchor coefficient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3AnchorNorming.lean#L59-L67
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3AnchorNorming.lean#L59-L67

import Definitions.hex_15.hex_ca.Def_O3_Anchor
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
set_option autoImplicit true
open O3
open O3.Stage3Anchor

theorem O3.Stage3Anchor.inv_rpow_anchor_coefficient {q n : ℝ} (hn : 0 < n) :
    1 / n ^ (q - 1) = n⁻¹ * n ^ (2 - q) := by sorry
