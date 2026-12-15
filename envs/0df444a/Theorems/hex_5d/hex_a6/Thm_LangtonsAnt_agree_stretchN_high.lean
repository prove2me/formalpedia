-- Prove2me | Theorems.hex_5d.hex_a6.Thm_LangtonsAnt_agree_stretchN_high
-- name    : LangtonsAnt.agree_stretchN_high
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:50.977896+00:00
-- url     : https://prove2.me/theorems/5da6bdc3-98f4-5321-badb-95de0a6ce76e
-- title:
--   Regional agreement between a translated state and a high-side stretch
-- statement:
--   Let $L : \mathrm{Leveling}$, $s \in \mathbb{Z}$, $n \in \mathbb{N}$, $\tau : \mathrm{State}$, and $R \subseteq \mathbb{Z}^2$. Suppose $\tau.\mathrm{pos} \in R$ and every cell of $R$ lies at or above the seam ($\forall z \in R,\; s \le L.\mathrm{lev}(z)$). Then the translated state $\mathrm{shift}(n \cdot L.u, \tau)$ and the stretched state $\mathrm{stretchN}(L, s, n, \tau)$ agree on the translated region $R + n \cdot L.u = \{z \in \mathbb{Z}^2 : z - n \cdot L.u \in R\}$:
--
--   $$\mathrm{Agree}\bigl(z \mapsto R(z - n \cdot L.u),\; \mathrm{shift}(n \cdot L.u, \tau),\; \mathrm{stretchN}(L, s, n, \tau)\bigr).$$
--
--   This supplies the agreement hypothesis needed to transfer high-side highway certificates across stretched seams.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 1632–1641).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L1632-L1641

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.agree_stretchN_high {L : Leveling} {s : Int} (n : Nat) {τ : State} {R : Cell → Prop}
    (hant : R τ.pos) (hside : ∀ z, R z → s ≤ L.lev z) :
    Agree (fun z => R (z - Cell.nsmul n L.u)) (shift (Cell.nsmul n L.u) τ) (stretchN L s n τ) := by sorry
