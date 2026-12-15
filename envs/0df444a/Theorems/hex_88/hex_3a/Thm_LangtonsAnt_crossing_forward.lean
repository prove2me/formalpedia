-- Prove2me | Theorems.hex_88.hex_3a.Thm_LangtonsAnt_crossing_forward
-- name    : LangtonsAnt.crossing_forward
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:49.803101+00:00
-- url     : https://prove2.me/theorems/883a51fe-72aa-59fa-adc7-69679a4e6dfa
-- title:
--   Forward crossing theorem for $n$ inserted periods
-- statement:
--   Let $L : \mathrm{Leveling}$ and $P \in \mathbb{N}$ with $P > 0$. For every $n \in \mathbb{N}$, $\sigma : \mathrm{State}$, and seams $s, s' \in \mathbb{Z}$ satisfying $\mathrm{CrossForward}(L, P, \sigma, s, s')$, executing $P n$ steps transfers all $n$ stretched periods from the front seam $s'$ to the wake seam $s$:
--
--   $$\mathrm{run}(P \cdot n, \mathrm{stretchN}(L, s', n, \sigma)) = \mathrm{stretchN}(L, s, n, \sigma).$$
--
--   This is Lemma 3.4(a), justifying the forward-crossing rule of single- and multi-corridor insertion theorems.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 489–519).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L489-L519

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.crossing_forward {L : Leveling} {P : Nat} (hP : 0 < P) :
    ∀ (n : Nat) (σ : State) (s s' : Int), CrossForward L P σ s s' →
      run (P * n) (stretchN L s' n σ) = stretchN L s n σ := by sorry
