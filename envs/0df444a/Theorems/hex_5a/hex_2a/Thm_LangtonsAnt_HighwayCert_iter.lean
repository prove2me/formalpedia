-- Prove2me | Theorems.hex_5a.hex_2a.Thm_LangtonsAnt_HighwayCert_iter
-- name    : LangtonsAnt.HighwayCert.iter
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:14.518347+00:00
-- url     : https://prove2.me/theorems/5a2a6ea8-5446-59e7-8102-aadf765baf95
-- title:
--   Multi-period position formula from a highway certificate
-- statement:
--   Let $Q \in \mathbb{N}$ satisfy $Q > 0$, let $w \in \mathbb{Z}^2$, $R : \mathrm{Cell} \to \mathrm{Prop}$, and $\tau : \mathrm{State}$, and assume `c : HighwayCert Q w R τ`. Then for all period counts $m \in \mathbb{N}$ and offsets $i \in \mathbb{N}$:
--
--   $$\bigl(\mathrm{run}\; (i + Q \cdot m)\; \tau\bigr).\mathrm{pos} = (\mathrm{run}\; i\; \tau).\mathrm{pos} + m \cdot w.$$
--
--   This reduces every post-certificate ant position to a single base period $i < Q$ plus an integer multiple of the drift $w$.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.HighwayCert.iter` in module `LangtonsAnt.ListsMany` (lines 161–167).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/ListsMany.lean#L161-L167

import Definitions.hex_34.hex_0b.Def_LangtonsAnt_ListsMany
open LangtonsAnt

theorem LangtonsAnt.HighwayCert.iter {Q : Nat} {w : Cell} {R : Cell → Prop} {τ : State} (c : HighwayCert Q w R τ)
    (hQ : 0 < Q) : ∀ (m i : Nat), (run (i + Q * m) τ).pos = (run i τ).pos + Cell.nsmul m w := by sorry
