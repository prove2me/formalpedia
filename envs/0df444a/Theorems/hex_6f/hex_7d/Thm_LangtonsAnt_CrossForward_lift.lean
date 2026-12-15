-- Prove2me | Theorems.hex_6f.hex_7d.Thm_LangtonsAnt_CrossForward_lift
-- name    : LangtonsAnt.CrossForward.lift
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:36.939327+00:00
-- url     : https://prove2.me/theorems/6f7d09f6-d8cf-571e-8467-59f1727eb27b
-- title:
--   Lifting forward-crossing hypotheses across one wake stretch
-- statement:
--   Let $L : \mathrm{Leveling}$, $P \in \mathbb{N}$ with $P > 0$, $\sigma : \mathrm{State}$, and $s, s' \in \mathbb{Z}$. If $\sigma$ satisfies the forward-crossing certificate $\mathrm{CrossForward}(L, P, \sigma, s, s')$ at seams $s$ and $s'$, then the stretched state $\mathrm{stretch}(L, s, \sigma)$ satisfies the same certificate four levels higher:
--
--   $$\mathrm{CrossForward}(L, P, \mathrm{stretch}(L, s, \sigma), s + 4, s' + 4).$$
--
--   This lifting property (Step 3 of Lemma 3.4(a)) enables repeated absorption of $n$ periods in a forward crossing.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 452–487).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L452-L487

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.CrossForward.lift {L : Leveling} {P : Nat} {σ : State} {s s' : Int} (hP : 0 < P)
    (h : CrossForward L P σ s s') : CrossForward L P (stretch L s σ) (s + 4) (s' + 4) := by sorry
