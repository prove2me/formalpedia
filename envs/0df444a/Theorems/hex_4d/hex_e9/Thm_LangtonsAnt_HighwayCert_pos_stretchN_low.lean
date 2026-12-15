-- Prove2me | Theorems.hex_4d.hex_e9.Thm_LangtonsAnt_HighwayCert_pos_stretchN_low
-- name    : LangtonsAnt.HighwayCert.pos_stretchN_low
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:04.040728+00:00
-- url     : https://prove2.me/theorems/4de92f65-584a-5ab4-8f15-80514ec149fa
-- title:
--   Exact highway trajectory preservation under low-side stretching
-- statement:
--   Let $L : \mathrm{Leveling}$, $Q > 0$, $w \in \mathbb{Z}^2$, $R \subseteq \mathbb{Z}^2$, $\tau : \mathrm{State}$, $s \in \mathbb{Z}$, and $n \in \mathbb{N}$. If $\tau$ carries a highway certificate $\mathrm{HighwayCert}(Q, w, R, \tau)$ whose region lies strictly below $s$ ($\forall z \in R,\; L.\mathrm{lev}(z) < s$), then the stretched state follows the exact same sequence of positions as $\tau$ forever:
--
--   $$\forall j \in \mathbb{N}, \quad (\mathrm{run}(j, \mathrm{stretchN}(L, s, n, \tau))).\mathrm{pos} = (\mathrm{run}(j, \tau)).\mathrm{pos}.$$
--
--   This yields the low-side tail position identity in the complete three-part Insertion Theorem (`insertion_complete_low`).
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 1656–1660).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L1656-L1660

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.HighwayCert.pos_stretchN_low {L : Leveling} {Q : Nat} {w : Cell} {R : Cell → Prop} {τ : State}
    (c : HighwayCert Q w R τ) (hQ : 0 < Q) (s : Int) (n : Nat) (hside : ∀ z, R z → L.lev z < s) :
    ∀ j, (run j (stretchN L s n τ)).pos = (run j τ).pos := by sorry
