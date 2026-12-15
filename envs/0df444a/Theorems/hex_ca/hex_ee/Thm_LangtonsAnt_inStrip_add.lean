-- Prove2me | Theorems.hex_ca.hex_ee.Thm_LangtonsAnt_inStrip_add
-- name    : LangtonsAnt.inStrip_add
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:20.783778+00:00
-- url     : https://prove2.me/theorems/caee3541-7df9-59ab-9c87-ac2c4d30b9f6
-- title:
--   Forward invariance of a diagonal half-strip under its drift vector
-- statement:
--   Let $w : \mathrm{Drift}$ be a diagonal drift, $r : \mathrm{Strip}$ a half-strip specified by level lower bound $r.\mathrm{amin}$ and transverse bounds $[r.\mathrm{bmin}, r.\mathrm{bmax}]$, and $z \in \mathbb{Z}^2$ a cell. If `inStrip w r z = true`, then translating by $w.\mathrm{vec}$ remains in the strip:
--
--   $$\mathrm{inStrip}(w, r, z) = \mathrm{true} \implies \mathrm{inStrip}(w, r, z + w.\mathrm{vec}) = \mathrm{true}.$$
--
--   This establishes the forward-invariance condition $R + w.\mathrm{vec} \subseteq R$ required by the Highway Lemma on executable half-strip regions.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.inStrip_add` in `LangtonsAnt.Checker` (lines 443–449).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Checker.lean#L443-L449

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
open LangtonsAnt

theorem LangtonsAnt.inStrip_add (w : Drift) (r : Strip) (z : Cell) (h : inStrip w r z = true) :
    inStrip w r (z + w.vec) = true := by sorry
