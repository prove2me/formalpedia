-- Prove2me | Theorems.hex_c2.hex_83.Thm_LangtonsAnt_HighwayCert_highway
-- name    : LangtonsAnt.HighwayCert.highway
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:50.88695+00:00
-- url     : https://prove2.me/theorems/c2836ecc-4ab8-5506-b356-0c60bfb0cf74
-- title:
--   Eternal periodic highway motion from a highway certificate
-- statement:
--   Let $Q \in \mathbb{N}$ with $Q > 0$, $w \in \mathbb{Z}^2$, $R \subseteq \mathbb{Z}^2$, and $\tau : \mathrm{State}$. Assume $c : \mathrm{HighwayCert}(Q, w, R, \tau)$, bundling the five hypotheses of the Highway Lemma on $R$: $R + w \subseteq R$, $(\mathrm{run}(j, \tau)).\mathrm{pos} \in R$ for all $j < Q$, $(\mathrm{run}(Q, \tau)).\mathrm{dir} = \tau.\mathrm{dir}$, $(\mathrm{run}(Q, \tau)).\mathrm{pos} = \tau.\mathrm{pos} + w$, and $(\mathrm{run}(Q, \tau)).\mathrm{col}(z + w) = \tau.\mathrm{col}(z)$ for all $z \in R$. Then $\tau$ exhibits eternal period-$Q$ motion with drift $w$:
--
--   $$\forall n \in \mathbb{N}, \quad (\mathrm{run}(n + Q, \tau)).\mathrm{pos} = (\mathrm{run}(n, \tau)).\mathrm{pos} + w.$$
--
--   This method unpacks a structured `HighwayCert` record directly into the periodic highway conclusion.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 1567–1569).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L1567-L1569

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.HighwayCert.highway {Q : Nat} {w : Cell} {R : Cell → Prop} {τ : State} (c : HighwayCert Q w R τ) (hQ : 0 < Q) :
    ∀ n, (run (n + Q) τ).pos = (run n τ).pos + w := by sorry
