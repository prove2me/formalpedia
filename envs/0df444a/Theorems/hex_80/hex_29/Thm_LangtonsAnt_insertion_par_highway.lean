-- Prove2me | Theorems.hex_80.hex_29.Thm_LangtonsAnt_insertion_par_highway
-- name    : LangtonsAnt.insertion_par_highway
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:04.353104+00:00
-- url     : https://prove2.me/theorems/8029093f-89f3-505e-abc0-7aa85d008b24
-- title:
--   Highway insertion for two parallel corridor stretches
-- statement:
--   Let $L : \mathrm{Leveling}$, $P > 0$, and $n_1, n_2 \in \mathbb{N}$. Assume a parallel base-run guard $\mathrm{GuardedPar}(L, P, \sigma, s_1, s_2, \tau, a, b, m_1, m_2)$ from initial state $\sigma$ and seams $s_1, s_2 \in \mathbb{Z}$ to terminal state $\tau$ and seams $a, b \in \mathbb{Z}$ with $m_1, m_2 \in \mathbb{N}$ crossings (where the outer seam never exceeds the inner seam), together with a terminal highway certificate $\mathrm{HighwayCert}(Q, w, R, \tau)$ with $Q > 0$ whose region $R$ lies entirely in one of the three level intervals determined by $a$ and $b$:
--
--   $$\bigl(\forall z \in R,\; L.\mathrm{lev}(z) < a\bigr) \;\lor\; \bigl(\forall z \in R,\; a \le L.\mathrm{lev}(z) < b\bigr) \;\lor\; \bigl(\forall z \in R,\; b \le L.\mathrm{lev}(z)\bigr).$$
--
--   Then the doubly stretched state eventually enters the period-$Q$, drift-$w$ highway:
--
--   $$\exists K \in \mathbb{N},\; \forall j \in \mathbb{N}, \quad \bigl(\mathrm{run}(K + j + Q, \mathrm{stretchN}(L, s_1, n_1, \mathrm{stretchN}(L, s_2, n_2, \sigma)))\bigr).\mathrm{pos} = \bigl(\mathrm{run}(K + j, \mathrm{stretchN}(L, s_1, n_1, \mathrm{stretchN}(L, s_2, n_2, \sigma)))\bigr).\mathrm{pos} + w.$$
--
--   This is Theorem 3.8 for parallel stretches along the same leveling, certifying two-parameter parallel families from a single base-run guard.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 1887–1897).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L1887-L1897

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.insertion_par_highway {L : Leveling} {P : Nat} (hP : 0 < P)
    (n₁ n₂ : Nat) {σ : State} {s₁ s₂ : Int} {τ : State} {a b : Int} {m₁ m₂ : Nat}
    (h : GuardedPar L P σ s₁ s₂ τ a b m₁ m₂)
    {Q : Nat} {w : Cell} {R : Cell → Prop} (hQ : 0 < Q) (c : HighwayCert Q w R τ)
    (hside : (∀ z, R z → L.lev z < a) ∨ (∀ z, R z → a ≤ L.lev z ∧ L.lev z < b) ∨
      (∀ z, R z → b ≤ L.lev z)) :
    ∃ K, ∀ j, (run (K + j + Q) (stretchN L s₁ n₁ (stretchN L s₂ n₂ σ))).pos
        = (run (K + j) (stretchN L s₁ n₁ (stretchN L s₂ n₂ σ))).pos + w := by sorry
