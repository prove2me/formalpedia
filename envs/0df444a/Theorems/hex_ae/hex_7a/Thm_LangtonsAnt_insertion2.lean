-- Prove2me | Theorems.hex_ae.hex_7a.Thm_LangtonsAnt_insertion2
-- name    : LangtonsAnt.insertion2
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:50.831056+00:00
-- url     : https://prove2.me/theorems/ae7acb77-bf70-58f2-ae5a-691ba1a187f7
-- title:
--   Two-corridor Insertion Theorem for guarded double stretches
-- statement:
--   Let $L_1, L_2 : \mathrm{Leveling}$, $P > 0$, $n_1, n_2 \in \mathbb{N}$, states $\sigma, \tau : \mathrm{State}$, initial seams $s_1, s_2 \in \mathbb{Z}$, final seams $a, b \in \mathbb{Z}$, and crossing counts $m_1, m_2 \in \mathbb{N}$. Assume $\mathrm{Guarded2}(L_1, L_2, P, n_2, \sigma, s_1, s_2, \tau, a, b, m_1, m_2)$, a derivation tracking transitions safe for both seams, inner and outer seam adjustments, $m_2$ inner crossings during which the inner-stretched run stays safe for the outer seam, and $m_1$ outer crossings in the inner-stretched state. Then there exists $k \in \mathbb{N}$ such that $\mathrm{run}(k, \sigma) = \tau$ and:
--
--   $$\mathrm{run}\bigl(k + P n_1 m_1 + P n_2 m_2,\; \mathrm{stretchN}(L_1, s_1, n_1, \mathrm{stretchN}(L_2, s_2, n_2, \sigma))\bigr) = \mathrm{stretchN}(L_1, a, n_1, \mathrm{stretchN}(L_2, b, n_2, \tau)).$$
--
--   This is the core synchronization result of Theorem 3.8, relating doubly stretched runs to their base run up to exact linear crossing delays.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 935–987).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L935-L987

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.insertion2 {L₁ L₂ : Leveling} {P : Nat} (hP : 0 < P) (n₁ : Nat) {n₂ : Nat} {σ : State}
    {s₁ s₂ : Int} {τ : State} {a b : Int} {m₁ m₂ : Nat}
    (h : Guarded2 L₁ L₂ P n₂ σ s₁ s₂ τ a b m₁ m₂) :
    ∃ k, run k σ = τ ∧
      run (k + P * n₁ * m₁ + P * n₂ * m₂) (stretchN L₁ s₁ n₁ (stretchN L₂ s₂ n₂ σ))
        = stretchN L₁ a n₁ (stretchN L₂ b n₂ τ) := by sorry
