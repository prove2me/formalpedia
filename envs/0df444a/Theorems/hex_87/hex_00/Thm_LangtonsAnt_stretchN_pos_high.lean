-- Prove2me | Theorems.hex_87.hex_00.Thm_LangtonsAnt_stretchN_pos_high
-- name    : LangtonsAnt.stretchN_pos_high
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:36.35927+00:00
-- url     : https://prove2.me/theorems/8700e7fc-158a-5530-a167-45f2ebbd1c0c
-- title:
--   Position displacement at or above the seam under $n$-period stretching
-- statement:
--   Let $L : \mathrm{Leveling}$ and $s \in \mathbb{Z}$. For every $n \in \mathbb{N}$ and state $\sigma : \mathrm{State}$ whose ant stands at or above the seam ($s \le L.\mathrm{lev}(\sigma.\mathrm{pos})$), $n$-fold stretching translates the ant's position by $n \cdot L.u$ (`Cell.nsmul n L.u`):
--
--   $$(\mathrm{stretchN}(L, s, n, \sigma)).\mathrm{pos} = \sigma.\mathrm{pos} + n \cdot L.u.$$
--
--   This provides the high-side branch of the closed-form ant position formula for stretched states.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 337–344).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L337-L344

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.stretchN_pos_high (L : Leveling) (s : Int) :
    ∀ (n : Nat) (σ : State), s ≤ L.lev σ.pos → (stretchN L s n σ).pos = σ.pos + Cell.nsmul n L.u := by sorry
