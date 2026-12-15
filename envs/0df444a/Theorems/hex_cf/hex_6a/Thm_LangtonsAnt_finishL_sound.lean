-- Prove2me | Theorems.hex_cf.hex_6a.Thm_LangtonsAnt_finishL_sound
-- name    : LangtonsAnt.finishL_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:08.771804+00:00
-- url     : https://prove2.me/theorems/cf6a00b7-bef5-5048-b4b1-8ee98dd37ced
-- title:
--   Soundness of the terminal multi-stretch certificate check
-- statement:
--   Let $w : \mathrm{Drift}$, $b : \mathrm{Block}$, and $\tau : \mathrm{State}$ satisfy `hb : b.Ok τ`, let $\nu : \mathbb{N} \to \mathbb{N}$, and let $cs : \mathrm{List}\; \mathrm{Spec}$. If `finishL w b cs = true`, then there exists a half-strip $r : \mathrm{Strip}$ carrying a period-$P$ highway certificate for $\tau$ with drift $w.\mathrm{vec}$ that lies entirely on one side of every seam in `layers ν cs`:
--
--   $$\exists r : \mathrm{Strip}, \quad \mathrm{HighwayCert}\; P\; w.\mathrm{vec}\; (\lambda z.\, \mathrm{inStrip}\; w\; r\; z = \mathrm{true})\; \tau \;\land\; \mathrm{Sided}\; (\lambda z.\, \mathrm{inStrip}\; w\; r\; z = \mathrm{true})\; (\mathrm{layers}\; \nu\; cs).$$
--
--   This validates the terminal certificate at the final block of both `checkL` and `listFrom`.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.finishL_sound` in module `LangtonsAnt.CheckerMany` (lines 396–408).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CheckerMany.lean#L396-L408

import Definitions.hex_35.hex_f6.Def_LangtonsAnt_CheckerMany
open LangtonsAnt

theorem LangtonsAnt.finishL_sound {w : Drift} {b : Block} {τ : State} (hb : b.Ok τ) (ν : Nat → Nat) {cs : List Spec}
    (h : finishL w b cs = true) :
    ∃ r : Strip, HighwayCert P w.vec (fun z => inStrip w r z = true) τ ∧
      Sided (fun z => inStrip w r z = true) (layers ν cs) := by sorry
