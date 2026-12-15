-- Prove2me | Theorems.hex_8b.hex_46.Thm_LangtonsAnt_crossing_forward_pos
-- name    : LangtonsAnt.crossing_forward_pos
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:50.199498+00:00
-- url     : https://prove2.me/theorems/8b460671-6e22-59d9-b2c7-4d54de8a439e
-- title:
--   Ant positions during the inserted periods of a forward crossing
-- statement:
--   Let $L : \mathrm{Leveling}$ and $P \in \mathbb{N}$ with $P > 0$. For every $n \in \mathbb{N}$, $\sigma : \mathrm{State}$, and seams $s, s' \in \mathbb{Z}$ satisfying $\mathrm{CrossForward}(L, P, \sigma, s, s')$, and for every period index $j < n$ and intra-period offset $i \le P$, the ant's position at step $P j + i$ of the stretched run is the base block position at step $i$ shifted by $j \cdot L.u$:
--
--   $$(\mathrm{run}(P \cdot j + i, \mathrm{stretchN}(L, s', n, \sigma))).\mathrm{pos} = (\mathrm{run}(i, \sigma)).\mathrm{pos} + j \cdot L.u.$$
--
--   This second part of Lemma 3.4(a) explicitly locates every cell visited during the inserted periods of a forward crossing, supporting footprint tracking and multi-corridor clearance.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 555–582).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L555-L582

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.crossing_forward_pos {L : Leveling} {P : Nat} (hP : 0 < P) :
    ∀ (n : Nat) (σ : State) (s s' : Int), CrossForward L P σ s s' →
      ∀ j i, j < n → i ≤ P →
        (run (P * j + i) (stretchN L s' n σ)).pos = (run i σ).pos + Cell.nsmul j L.u := by sorry
