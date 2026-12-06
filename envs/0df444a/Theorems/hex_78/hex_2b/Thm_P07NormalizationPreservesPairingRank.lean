-- Prove2me | Theorems.hex_78.hex_2b.Thm_P07NormalizationPreservesPairingRank
-- name    : P07NormalizationPreservesPairingRank
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T17:10:36.495528+00:00
-- url     : https://prove2.me/theorems/782b5889-2180-582e-aa3d-d6b80ea01adf
-- title:
--   Elementary P07 shear normalization preserves the pairing rank
-- statement:
--   For every four-form coefficient function $g$ over $\mathbb F_2$ on eight variables, let $W(g)$ be its pairing matrix indexed by two-element subsets. The explicit sixteen-shear normalization $N(g)$ satisfies
--   $$\operatorname{rank}W(N(g))=\operatorname{rank}W(g).$$
--   No effectiveness assumption is required. Together with coefficient-level normalization, this is a step toward transferring low-rank arguments out of normal form; it does not by itself prove the full rank spectrum.
-- source:
--   P07 coefficient-normalization theorem https://prove2.me/theorems/d47ba496-5344-5e77-8941-2cce36cea1c5; background research event https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T103030Z.jsonl

import Definitions.hex_15.hex_9a.Def_P07NormalizationShears

theorem P07NormalizationPreservesPairingRank (g : P07FourForm.Normalize.Support → ZMod 2) :
    (P07FourForm.pairing (P07FourForm.Normalize.normalize g)).rank =
      (P07FourForm.pairing g).rank := by sorry
