-- Prove2me | Theorems.hex_48.hex_de.Thm_tendsto_bot_of_strictMonoOn_image
-- name    : tendsto_bot_of_strictMonoOn_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:37:56.539598+00:00
-- url     : https://prove2.me/theorems/48dee0ac-c149-5de5-9d84-77585568631d
-- title:
--   tendsto bot of strict Mono On image: tendsto bot of strict Mono On image
-- statement:
--   A strictly monotone map of `Ioo p v` onto `Ioo q w` tends to `q` at the bottom end.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/TransitionMono.lean#L36-L44
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/TransitionMono.lean#L36-L44

import Mathlib
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono
set_option autoImplicit true
open Set Filter Topology

theorem tendsto_bot_of_strictMonoOn_image {p v q w : NNReal} (hpv : p < v)
    {f : NNReal → NNReal} (hm : StrictMonoOn f (Ioo p v))
    (himg : f '' Ioo p v = Ioo q w) :
    Tendsto f (𝓝[>] p) (𝓝 q) := by sorry
