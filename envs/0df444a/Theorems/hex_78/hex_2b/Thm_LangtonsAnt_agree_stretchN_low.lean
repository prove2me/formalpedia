-- Prove2me | Theorems.hex_78.hex_2b.Thm_LangtonsAnt_agree_stretchN_low
-- name    : LangtonsAnt.agree_stretchN_low
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:51.368111+00:00
-- url     : https://prove2.me/theorems/782b3825-616f-5e4b-a095-dc2312186728
-- title:
--   Regional agreement with an $n$-period stretched state below the seam
-- statement:
--   Let $L : \mathrm{Leveling}$, $s \in \mathbb{Z}$, $n \in \mathbb{N}$, $\tau : \mathrm{State}$, and $R \subseteq \mathbb{Z}^2$. Suppose $\tau.\mathrm{pos} \in R$ and every cell of $R$ lies strictly below the seam ($\forall z \in R,\; L.\mathrm{lev}(z) < s$). Then $\tau$ and $\mathrm{stretchN}(L, s, n, \tau)$ agree on $R$:
--
--   $$\mathrm{Agree}(R, \tau, \mathrm{stretchN}(L, s, n, \tau)).$$
--
--   This provides the agreement hypothesis needed to transfer below-seam highway certificates to stretched states.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 1627–1630).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L1627-L1630

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.agree_stretchN_low {L : Leveling} {s : Int} (n : Nat) {τ : State} {R : Cell → Prop}
    (hant : R τ.pos) (hside : ∀ z, R z → L.lev z < s) : Agree R τ (stretchN L s n τ) := by sorry
