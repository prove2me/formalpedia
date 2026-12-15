-- Prove2me | Theorems.hex_7f.hex_35.Thm_LangtonsAnt_CrossBackward_lift
-- name    : LangtonsAnt.CrossBackward.lift
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:50.447854+00:00
-- url     : https://prove2.me/theorems/7f359cb1-a8c0-56bf-826c-cca039fb6858
-- title:
--   Preservation of backward-crossing hypotheses under wake stretching
-- statement:
--   Let $L : \mathrm{Leveling}$, $P \in \mathbb{N}$ with $P > 0$, $\sigma : \mathrm{State}$, and $s, s' \in \mathbb{Z}$. If $\sigma$ satisfies the backward-crossing certificate $\mathrm{CrossBackward}(L, P, \sigma, s, s')$, then stretching at the wake seam $s'$ preserves the certificate at the same seams $s$ and $s'$:
--
--   $$\mathrm{CrossBackward}(L, P, \mathrm{stretch}(L, s', \sigma), s, s').$$
--
--   This preservation property (Step 3 of Lemma 3.4(b)) enables repeated absorption of $n$ inserted periods during a backward crossing.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 615–648).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L615-L648

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.CrossBackward.lift {L : Leveling} {P : Nat} {σ : State} {s s' : Int} (hP : 0 < P)
    (h : CrossBackward L P σ s s') : CrossBackward L P (stretch L s' σ) s s' := by sorry
