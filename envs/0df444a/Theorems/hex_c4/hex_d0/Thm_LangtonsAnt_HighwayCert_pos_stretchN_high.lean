-- Prove2me | Theorems.hex_c4.hex_d0.Thm_LangtonsAnt_HighwayCert_pos_stretchN_high
-- name    : LangtonsAnt.HighwayCert.pos_stretchN_high
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:03.906428+00:00
-- url     : https://prove2.me/theorems/c4d0a026-7f9b-5e24-b4d7-d8eabab9d7d7
-- title:
--   Exact shifted highway trajectory under high-side stretching
-- statement:
--   Let $L : \mathrm{Leveling}$, $Q > 0$, $w \in \mathbb{Z}^2$, $R \subseteq \mathbb{Z}^2$, $\tau : \mathrm{State}$, $s \in \mathbb{Z}$, and $n \in \mathbb{N}$. If $\tau$ carries a highway certificate $\mathrm{HighwayCert}(Q, w, R, \tau)$ whose region lies at or above $s$ ($\forall z \in R,\; s \le L.\mathrm{lev}(z)$), then at every step $j \in \mathbb{N}$ the stretched state occupies the position of $\tau$ translated by $n \cdot L.u$:
--
--   $$\forall j \in \mathbb{N}, \quad (\mathrm{run}(j, \mathrm{stretchN}(L, s, n, \tau))).\mathrm{pos} = (\mathrm{run}(j, \tau)).\mathrm{pos} + n \cdot L.u.$$
--
--   This provides the high-side tail position identity in the complete three-part Insertion Theorem (`insertion_complete_high`).
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 1662–1668).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L1662-L1668

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.HighwayCert.pos_stretchN_high {L : Leveling} {Q : Nat} {w : Cell} {R : Cell → Prop} {τ : State}
    (c : HighwayCert Q w R τ) (hQ : 0 < Q) (s : Int) (n : Nat) (hside : ∀ z, R z → s ≤ L.lev z) :
    ∀ j, (run j (stretchN L s n τ)).pos = (run j τ).pos + Cell.nsmul n L.u := by sorry
