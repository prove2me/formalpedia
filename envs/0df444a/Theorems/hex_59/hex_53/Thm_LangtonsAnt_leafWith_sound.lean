-- Prove2me | Theorems.hex_59.hex_53.Thm_LangtonsAnt_leafWith_sound
-- name    : LangtonsAnt.leafWith_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:57.328854+00:00
-- url     : https://prove2.me/theorems/595327a1-1399-565b-a4bc-919ee4595f3b
-- title:
--   Soundness of closing a guarded box leaf via a child-box verifier
-- statement:
--   Let $r, k \in \mathbb{N}$, $g : \mathrm{Box} \to \mathrm{Bool}$ with $\mathrm{BoxSound}\;r\;g$, $B : \mathrm{Box}$, $l : \mathrm{Line}$, and $us : \mathrm{List}\;\mathrm{Use}$. If $\mathrm{leafFits}\;k\;B\;l\;us = \mathrm{true}$ and $\mathrm{leafWith}\;g\;k\;B\;l\;us = \mathrm{true}$, then
--
--   $$\forall \nu\;t,\; \mathrm{FirstAt}\;(\mathrm{boxAt}\;B\;\nu)\;t \implies \mathrm{Closed}\;(r + 1)\;(\mathrm{boxAt}\;B\;\nu)\;(t + 1).$$
--
--   This turns any sound depth-$r$ box verifier `g` into a depth-$(r+1)$ leaf checker for guarded line boxes.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.ThreeCells` (lines 65–73).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/ThreeCells.lean#L65-L73

import Definitions.hex_e8.hex_b9.Def_LangtonsAnt_ThreeCells
open LangtonsAnt

theorem LangtonsAnt.leafWith_sound {r : Nat} {g : Box → Bool} (hg : BoxSound r g) {k : Nat} {B : Box} {l : Line}
    {us : List Use} (hfit : leafFits k B l us = true) (h : leafWith g k B l us = true) :
    ∀ ν t, FirstAt (boxAt B ν) t → Closed (r + 1) (boxAt B ν) (t + 1) := by sorry
