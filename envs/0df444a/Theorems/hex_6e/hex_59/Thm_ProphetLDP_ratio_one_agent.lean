-- Prove2me | Theorems.hex_6e.hex_59.Thm_ProphetLDP_ratio_one_agent
-- name    : ProphetLDP.ratio_one_agent
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:26:55.772159+00:00
-- url     : https://prove2.me/theorems/6e5905a1-3d69-5969-bce8-f1dd1e40ab06
-- title:
--   Single-agent private prophet ratio
-- statement:
--   For a single nonnegative integrable draw, the worst-case ratio of the private stopping value to the private prophet value equals
--   $$
--   C_{\varepsilon,1}=1
--   $$
--   for every nonnegative privacy budget. The infimum ranges over laws with positive private prophet value. This is the single-agent case treated separately in the proof of Theorem 6.3.
-- source:
--   Azize et al., Prophet Inequalities under Local Differential Privacy, Appendix C.2, p. 29, single-agent case of the proof of Theorem 6.3, https://arxiv.org/pdf/2606.21524v1#page=30

import Definitions.hex_2e.hex_86.Def_ProphetLDP_L
import Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass
open ProphetLDP

theorem ProphetLDP.ratio_one_agent (ε : ℝ) (hε : 0 ≤ ε) : ratioInf 1 (W ε) (Lε ε) = 1 := by sorry
