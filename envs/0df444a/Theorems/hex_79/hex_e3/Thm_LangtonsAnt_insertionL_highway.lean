-- Prove2me | Theorems.hex_79.hex_e3.Thm_LangtonsAnt_insertionL_highway
-- name    : LangtonsAnt.insertionL_highway
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:05.648501+00:00
-- url     : https://prove2.me/theorems/79e32c5b-62fd-569d-bb3c-984678471787
-- title:
--   Highway corollary of the multi-corridor Insertion Theorem
-- statement:
--   Let $P, Q > 0$, let $\sigma, \tau$ be states, let $As_0, As$ be layer lists, let $K \in \mathbb{N}$, let $w \in \mathbb{Z}^2$, and let $R : \mathrm{Cell} \to \mathrm{Prop}$. Suppose `GuardedL P σ As₀ τ As K` holds, $\tau$ carries a highway certificate `HighwayCert Q w R τ`, and $R$ lies on one side of every final seam (`Sided R As`). Then there exists an onset time $T \in \mathbb{N}$ such that
--
--   $$\forall j \in \mathbb{N}, \quad (\mathrm{run}_{T + j + Q}(\mathrm{stack}_{As_0}(\sigma))).\mathrm{pos} = (\mathrm{run}_{T + j}(\mathrm{stack}_{As_0}(\sigma))).\mathrm{pos} + w.$$
--
--   This is the main highway-convergence consequence of the multi-corridor Insertion Theorem, settling arbitrary multi-parameter families once a base guard ends in a one-sided highway certificate.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.insertionL_highway` in `LangtonsAnt.StretchMany` (lines 855–865).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/StretchMany.lean#L855-L865

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
open LangtonsAnt

theorem LangtonsAnt.insertionL_highway {P : Nat} (hP : 0 < P) {σ : State} {As₀ : List Layer} {τ : State} {As : List Layer}
    {K : Nat} (h : GuardedL P σ As₀ τ As K) {Q : Nat} {w : Cell} {R : Cell → Prop} (hQ : 0 < Q)
    (c : HighwayCert Q w R τ) (hside : Sided R As) :
    ∃ T, ∀ j, (run (T + j + Q) (stack As₀ σ)).pos = (run (T + j) (stack As₀ σ)).pos + w := by sorry
