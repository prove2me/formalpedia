-- Prove2me | Theorems.hex_70.hex_d3.Thm_LangtonsAnt_stretchN_seam
-- name    : LangtonsAnt.stretchN_seam
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:36.449817+00:00
-- url     : https://prove2.me/theorems/70d31d86-fbf1-5d7b-adc6-3646018ec93b
-- title:
--   Seam invariance of $n$-period stretching across a periodic band
-- statement:
--   Let $L : \mathrm{Leveling}$ and $s, s' \in \mathbb{Z}$ with $s \le s'$. For every $n \in \mathbb{N}$ and state $\sigma : \mathrm{State}$, if $\sigma.\mathrm{col}(z) = \sigma.\mathrm{col}(z - L.u)$ for all $z$ with $s \le L.\mathrm{lev}(z) < s'$ and either $L.\mathrm{lev}(\sigma.\mathrm{pos}) < s$ or $s' \le L.\mathrm{lev}(\sigma.\mathrm{pos})$, then $n$-fold stretching at $s$ equals $n$-fold stretching at $s'$:
--
--   $$\mathrm{stretchN}(L, s, n, \sigma) = \mathrm{stretchN}(L, s', n, \sigma).$$
--
--   This is Lemma 3.3, justifying the `seamUp` and `seamDown` transitions in single- and multi-corridor guards.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 297–311).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L297-L311

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.stretchN_seam (L : Leveling) (s s' : Int) (hs : s ≤ s') :
    ∀ (n : Nat) (σ : State), (∀ z, s ≤ L.lev z → L.lev z < s' → σ.col z = σ.col (z - L.u)) →
      (L.lev σ.pos < s ∨ s' ≤ L.lev σ.pos) → stretchN L s n σ = stretchN L s' n σ := by sorry
