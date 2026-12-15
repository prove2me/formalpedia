-- Prove2me | Theorems.hex_ce.hex_4f.Thm_LangtonsAnt_mvs_lt
-- name    : LangtonsAnt.mvs_lt
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:05.362792+00:00
-- url     : https://prove2.me/theorems/ce4f8772-a0f2-50c1-a0b3-ef1e6d6c6c42
-- title:
--   Preservation of strict upper level bounds by transparent stacks
-- statement:
--   Let $L : \mathrm{Leveling}$, $\mathrm{lo}, \mathrm{hi} \in \mathbb{Z}$, and $\mathrm{As} : \mathrm{List}\;\mathrm{Layer}$ be a stack such that every layer in $\mathrm{As}$ is transparent for $L$ on $[\mathrm{lo}, \mathrm{hi})$ ($\mathrm{All}(\mathrm{Transp}(L, \mathrm{lo}, \mathrm{hi}), \mathrm{As})$: each layer preserves $L$-levels and commutes with $\pm L.u$ inside $[\mathrm{lo}, \mathrm{hi})$ and moves no cell across either endpoint). For any threshold $c \in \mathbb{Z}$ with $\mathrm{lo} \le c \le \mathrm{hi}$ and any cell $p \in \mathbb{Z}^2$ with $L.\mathrm{lev}(p) < c$, the displaced cell remains strictly below $c$:
--
--   $$L.\mathrm{lev}(p) < c \implies L.\mathrm{lev}(\mathrm{mvs}(\mathrm{As}, p)) < c.$$
--
--   This preserves low-side seam bounds when lifting a base run through an inner transparent stack.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.StretchMany` (lines 192–199).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/StretchMany.lean#L192-L199

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
open LangtonsAnt
variable {L : Leveling} {lo hi : Int}

theorem LangtonsAnt.mvs_lt {As : List Layer} (h : All (Transp L lo hi) As) {c : Int} (h1 : lo ≤ c) (h2 : c ≤ hi)
    (p : Cell) (hp : L.lev p < c) : L.lev (mvs As p) < c := by sorry
