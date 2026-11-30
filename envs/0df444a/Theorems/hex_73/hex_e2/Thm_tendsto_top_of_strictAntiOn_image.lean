-- Prove2me | Theorems.hex_73.hex_e2.Thm_tendsto_top_of_strictAntiOn_image
-- name    : tendsto_top_of_strictAntiOn_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:23:01.942298+00:00
-- url     : https://prove2.me/theorems/73e2e500-1d20-581b-8fa4-cf8b4528b094
-- title:
--   tendsto top of strict Anti On image: tendsto top of strict Anti On image
-- statement:
--   A strictly antitone map of `Ioo p v` onto `Ioo q w` tends to `q` at the top end.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/GlueCore.lean#L22-L30
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/GlueCore.lean#L22-L30

import Mathlib
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono
import Definitions.hex_aa.hex_7f.Def_OneMfld_GlueCore
set_option autoImplicit true
open Set Filter Topology

theorem tendsto_top_of_strictAntiOn_image {p v q w : NNReal} (hpv : p < v)
    {f : NNReal → NNReal} (hm : StrictAntiOn f (Ioo p v))
    (himg : f '' Ioo p v = Ioo q w) :
    Tendsto f (𝓝[<] v) (𝓝 q) := by sorry
