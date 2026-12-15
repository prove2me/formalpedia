-- Prove2me | Theorems.hex_96.hex_27.Thm_LangtonsAnt_GuardedPar_le
-- name    : LangtonsAnt.GuardedPar.le
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:50.86919+00:00
-- url     : https://prove2.me/theorems/96278577-928b-5f20-aa58-41248c960676
-- title:
--   Seam ordering invariant for parallel double-stretch guards
-- statement:
--   Let $L : \mathrm{Leveling}$ and $P \in \mathbb{N}$ with $P > 0$. For any base states $\sigma, \tau : \mathrm{State}$, initial seams $s_1, s_2 \in \mathbb{Z}$, terminal seams $a, b \in \mathbb{Z}$, and crossing counts $m_1, m_2 \in \mathbb{N}$, if $\mathrm{GuardedPar}(L, P, \sigma, s_1, s_2, \tau, a, b, m_1, m_2)$ holds, then the lower (outer) seam remains at or below the upper (inner) seam:
--
--   $$a \le b.$$
--
--   This invariant ensures that the upper stretch never modifies levels at or below the lower seam throughout a parallel guard.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 1504–1523).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L1504-L1523

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.GuardedPar.le {L : Leveling} {P : Nat} (hP : 0 < P) {σ : State} {s₁ s₂ : Int} {τ : State}
    {a b : Int} {m₁ m₂ : Nat} (h : GuardedPar L P σ s₁ s₂ τ a b m₁ m₂) : a ≤ b := by sorry
