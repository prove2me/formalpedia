-- Prove2me | Theorems.hex_69.hex_5f.Thm_LangtonsAnt_HighwayCert_agree
-- name    : LangtonsAnt.HighwayCert.agree
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:51.287666+00:00
-- url     : https://prove2.me/theorems/695f3736-555a-5288-8e49-e97bb4baa3e7
-- title:
--   Transfer of a highway certificate under regional agreement
-- statement:
--   Let $Q \in \mathbb{N}$, $w \in \mathbb{Z}^2$, $R \subseteq \mathbb{Z}^2$, and $\tau, \tau' : \mathrm{State}$. If $\tau$ carries a highway certificate $\mathrm{HighwayCert}(Q, w, R, \tau)$ and $\tau'$ agrees with $\tau$ on $R$ ($\mathrm{Agree}(R, \tau, \tau')$), then $\tau'$ carries the same certificate on $R$:
--
--   $$\mathrm{HighwayCert}(Q, w, R, \tau) \;\land\; \mathrm{Agree}(R, \tau, \tau') \implies \mathrm{HighwayCert}(Q, w, R, \tau').$$
--
--   Preserving the certificate structure itself allows highway certificates to be transported sequentially across composed corridor stretches.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 1571–1584).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L1571-L1584

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.HighwayCert.agree {Q : Nat} {w : Cell} {R : Cell → Prop} {τ τ' : State} (c : HighwayCert Q w R τ)
    (h : Agree R τ τ') : HighwayCert Q w R τ' := by sorry
