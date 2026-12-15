-- Prove2me | Theorems.hex_a3.hex_db.Thm_LangtonsAnt_lineSound_accSet
-- name    : LangtonsAnt.lineSound_accSet
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:58.968713+00:00
-- url     : https://prove2.me/theorems/a3dbaeab-d2bb-565f-9325-1c06f6647776
-- title:
--   Line soundness of hash-set lookup over accepted line families
-- statement:
--   For every list of line certificates $L : \mathrm{List}\;\mathrm{Line}$, checking whether a line's family key $l.\mathrm{key} = (l.ds, l.\mathrm{cells}, l.w)$ belongs to the hash set $\mathrm{accSet}\;L$ of keys accepted by $\mathrm{Line.okQ}$ is a sound line verifier:
--
--   $$\mathrm{LineSound}\;(\mathrm{fun}\;l \Rightarrow (\mathrm{accSet}\;L).\mathrm{contains}\;l.\mathrm{key}).$$
--
--   This enables deduplicated verification in `B1s` and `B1t`, where each distinct line family is verified once and queried in constant time across box-tree leaves.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.LineSet` (lines 61–64).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/LineSet.lean#L61-L64

import Definitions.hex_0a.hex_56.Def_LangtonsAnt_LineSet
open LangtonsAnt

theorem LangtonsAnt.lineSound_accSet (L : List Line) : LineSound (fun l => (accSet L).contains l.key) := by sorry
