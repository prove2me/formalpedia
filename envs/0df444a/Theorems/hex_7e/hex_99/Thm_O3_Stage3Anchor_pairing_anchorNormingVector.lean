-- Prove2me | Theorems.hex_7e.hex_99.Thm_O3_Stage3Anchor_pairing_anchorNormingVector
-- name    : O3.Stage3Anchor.pairing_anchorNormingVector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:00.314162+00:00
-- url     : https://prove2.me/theorems/7e99c2cb-ba04-462a-86d0-7faac00fa897
-- title:
--   Stage3 Anchor: pairing anchor Norming Vector
-- statement:
--   Second frozen norming identity, with the exact source pairing order.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3AnchorNorming.lean#L99-L110
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3AnchorNorming.lean#L99-L110

import Definitions.hex_15.hex_ca.Def_O3_Anchor
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
set_option autoImplicit true
open O3
open O3.Stage3Anchor

theorem O3.Stage3Anchor.pairing_anchorNormingVector {p : ℝ} (hp : 1 < p) {d : ℕ}
    (g : Vec d) (hg : g ≠ 0) :
    pairing g (anchorNormingVector (conjugateExponent p) g) =
      lpNorm (conjugateExponent p) g := by sorry
