-- Prove2me | Theorems.hex_c6.hex_b3.Thm_LangtonsAnt_HighwayCert_pos_eq
-- name    : LangtonsAnt.HighwayCert.pos_eq
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:51.414061+00:00
-- url     : https://prove2.me/theorems/c6b352ba-5274-5a06-8e73-be243bb6d207
-- title:
--   Eternal trajectory identity for states agreeing on a certificate region
-- statement:
--   Let $Q \in \mathbb{N}$ with $Q > 0$, $w \in \mathbb{Z}^2$, $R \subseteq \mathbb{Z}^2$, and $\tau, \tau' : \mathrm{State}$. If $\tau$ carries a highway certificate $\mathrm{HighwayCert}(Q, w, R, \tau)$ and $\mathrm{Agree}(R, \tau, \tau')$, then the runs from $\tau'$ and $\tau$ occupy the exact same cell at every step $n \in \mathbb{N}$:
--
--   $$\forall n \in \mathbb{N}, \quad (\mathrm{run}(n, \tau')).\mathrm{pos} = (\mathrm{run}(n, \tau)).\mathrm{pos}.$$
--
--   This sharpens highway transfer from eventual periodicity to step-for-step position identity, used to track exact visited footprints along stretched highway tails.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 1586–1599).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L1586-L1599

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.HighwayCert.pos_eq {Q : Nat} {w : Cell} {R : Cell → Prop} {τ τ' : State} (c : HighwayCert Q w R τ)
    (hQ : 0 < Q) (h : Agree R τ τ') : ∀ n, (run n τ').pos = (run n τ).pos := by sorry
