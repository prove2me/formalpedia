-- Prove2me | Theorems.hex_53.hex_ef.Thm_LangtonsAnt_run_stretch_low
-- name    : LangtonsAnt.run_stretch_low
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:36.331308+00:00
-- url     : https://prove2.me/theorems/53ef8a09-0801-5861-aafc-01e443015609
-- title:
--   Low-side run commutation with one-period stretching
-- statement:
--   Let $L : \mathrm{Leveling}$ and $s \in \mathbb{Z}$. For every step count $k \in \mathbb{N}$ and state $\sigma : \mathrm{State}$, suppose the ant stays strictly below the four-level fill strip at all intermediate steps and below the seam at the final step:
--
--   $$\bigl(\forall i < k,\; L.\mathrm{lev}((\mathrm{run}(i, \sigma)).\mathrm{pos}) < s - 4\bigr) \;\land\; L.\mathrm{lev}((\mathrm{run}(k, \sigma)).\mathrm{pos}) < s.$$
--
--   Then $\mathrm{run}(k, \mathrm{stretch}(L, s, \sigma)) = \mathrm{stretch}(L, s, \mathrm{run}(k, \sigma))$. This lifts one-step low-side commutation to multi-step runs for iterated stretching and forward crossing blocks.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 168–184).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L168-L184

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.run_stretch_low (L : Leveling) (s : Int) :
    ∀ (k : Nat) (σ : State), (∀ i, i < k → L.lev (run i σ).pos < s - 4) → L.lev (run k σ).pos < s →
      run k (stretch L s σ) = stretch L s (run k σ) := by sorry
