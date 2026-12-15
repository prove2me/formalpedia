-- Prove2me | Theorems.hex_93.hex_45.Thm_LangtonsAnt_Side_safe
-- name    : LangtonsAnt.Side.safe
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:05.704697+00:00
-- url     : https://prove2.me/theorems/93456850-6d57-5290-b57e-cf26fa99db48
-- title:
--   Seam safety of runs trapped in drift-translated copies of a one-sided block
-- statement:
--   Let $LB$ be a leveling, $b \in \mathbb{Z}$ a seam, $u \in \mathbb{Z}^2$ a displacement vector, $P, J \in \mathbb{N}$, and $X, Y$ two states. Assume `Side LB b u P X` holds—meaning that during the first $P$ steps from $X$, either every visited cell has $LB$-level strictly below $b - 4$ and translation by $u$ preserves $\{p \mid LB.\mathrm{lev}(p) < b - 4\}$, or every visited cell has $LB$-level at least $b$ and translation by $u$ preserves $\{p \mid b \le LB.\mathrm{lev}(p)\}$. If for every $k \le J$ there exist $i \le P$ and $j \in \mathbb{N}$ such that
--
--   $$(\mathrm{run}_k(Y)).\mathrm{pos} = (\mathrm{run}_i(X)).\mathrm{pos} + j \cdot u,$$
--
--   then `Safe LB b J Y` holds. This guarantees that the periods inserted by an inner crossing never violate the seam safety of an outer layer.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.Side.safe` in `LangtonsAnt.StretchMany` (lines 398–416).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/StretchMany.lean#L398-L416

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
open LangtonsAnt

theorem LangtonsAnt.Side.safe {LB : Leveling} {b : Int} {u : Cell} {P : Nat} {X : State} (h : Side LB b u P X)
    {J : Nat} {Y : State}
    (hpos : ∀ k, k ≤ J → ∃ i j, i ≤ P ∧ (run k Y).pos = (run i X).pos + Cell.nsmul j u) :
    Safe LB b J Y := by sorry
