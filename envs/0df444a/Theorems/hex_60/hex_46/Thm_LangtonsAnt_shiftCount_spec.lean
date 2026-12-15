-- Prove2me | Theorems.hex_60.hex_46.Thm_LangtonsAnt_shiftCount_spec
-- name    : LangtonsAnt.shiftCount_spec
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:50.686909+00:00
-- url     : https://prove2.me/theorems/6046361b-b9e7-58a3-9406-ee94cf9a5344
-- title:
--   Piecewise characterization of the stretch pullback count
-- statement:
--   For any seam $s \in \mathbb{Z}$, stretch count $n \in \mathbb{N}$, and level $l \in \mathbb{Z}$, the recursively defined pullback count $\mathrm{shiftCount}(s, n, l) \in \mathbb{N}$ satisfies three mutually exclusive regimes:
--
--   1. if $l < s$, then $\mathrm{shiftCount}(s, n, l) = 0$;
--   2. if $s \le l < s + 4 n$, then $s - 4 \le l - 4 \cdot \mathrm{shiftCount}(s, n, l) < s$;
--   3. if $s + 4 n \le l$, then $\mathrm{shiftCount}(s, n, l) = n$.
--
--   This characterizes the level-dependent pullback index of Definition 3.1, determining which preimage cell supplies the color of any level-$l$ cell after $n$ stretches.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 1014–1040).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L1014-L1040

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.shiftCount_spec (s : Int) : ∀ (n : Nat) (l : Int),
    (l < s → shiftCount s n l = 0) ∧
    (s ≤ l → l < s + 4 * n → s - 4 ≤ l - 4 * (shiftCount s n l : Int) ∧ l - 4 * (shiftCount s n l : Int) < s) ∧
    (s + 4 * n ≤ l → shiftCount s n l = n) := by sorry
