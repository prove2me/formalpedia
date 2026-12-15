-- Prove2me | Theorems.hex_5e.hex_90.Thm_LangtonsAnt_shiftedBelow_col
-- name    : LangtonsAnt.shiftedBelow_col
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:37.894693+00:00
-- url     : https://prove2.me/theorems/5e90cab7-ef4b-5b0f-8bb5-332129a30d11
-- title:
--   Bitmask shift predicate implies half-plane coloring shift
-- statement:
--   Let $g_0, g_1 \in \mathbb{N}$ be clean bitmask grids ($\mathrm{Clean}(g_0)$ and $\mathrm{Clean}(g_1)$) satisfying $\mathrm{ShiftedBelow}(g_0, g_1)$, i.e., $(g_0 \bmod 2^{5120}) \gg 514 = g_1 \bmod 2^{4606}$. Then for every cell $z \in \mathbb{Z}^2$ in the half-plane $z.x + z.y \le -25$, the abstracted cell color of $z + (-2, -2)$ in $g_1$ equals the abstracted cell color of $z$ in $g_0$:
--
--   $$\bigl(\mathrm{decide}(\mathrm{InWin}(z + (-2, -2))) \mathbin{\&\&} g_1.\mathrm{testBit}(\mathrm{keyOf}(z + (-2, -2)))\bigr) = \bigl(\mathrm{decide}(\mathrm{InWin}(z)) \mathbin{\&\&} g_0.\mathrm{testBit}(\mathrm{keyOf}(z))\bigr).$$
--
--   This translates a single natural-number bitshift check into hypothesis (H2) of the Highway Lemma on the half-plane $x + y \le -25$.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Bitmask` (lines 277–310).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Bitmask.lean#L277-L310

import Definitions.hex_b5.hex_fe.Def_LangtonsAnt_Bitmask
open LangtonsAnt

theorem LangtonsAnt.shiftedBelow_col {g0 g1 : Nat} (h : ShiftedBelow g0 g1) (h0 : Clean g0) (h1 : Clean g1)
    (z : Cell) (hz : z.x + z.y ≤ -25) :
    (decide (InWin (z + ⟨-2, -2⟩)) && g1.testBit (keyOf (z + ⟨-2, -2⟩))) =
      (decide (InWin z) && g0.testBit (keyOf z)) := by sorry
