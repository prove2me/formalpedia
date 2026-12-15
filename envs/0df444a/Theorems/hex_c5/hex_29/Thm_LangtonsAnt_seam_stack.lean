-- Prove2me | Theorems.hex_c5.hex_29.Thm_LangtonsAnt_seam_stack
-- name    : LangtonsAnt.seam_stack
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:05.121719+00:00
-- url     : https://prove2.me/theorems/c529e77b-e81d-5044-be93-49e852b480fc
-- title:
--   Moving an outer seam through a periodic band over a transparent stack
-- statement:
--   Let $L$ be a leveling with displacement vector $L.u$, let $s, s' \in \mathbb{Z}$ satisfy $s \le s'$, let $n \in \mathbb{N}$, let $\tau$ be a state, and let $Cs$ be a list of inner layers. Assume that:
--
--   1. every layer in $Cs$ is transparent for $L$ on $[s - 4, s')$ (`All (Transp L (s - 4) s') Cs`);
--   2. the coloring of $\tau$ is $L.u$-periodic on $[s, s')$, i.e., $\tau.\mathrm{col}(z) = \tau.\mathrm{col}(z - L.u)$ whenever $s \le L.\mathrm{lev}(z) < s'$; and
--   3. the ant of $\tau$ lies outside $[s, s')$, i.e., $L.\mathrm{lev}(\tau.\mathrm{pos}) < s$ or $s' \le L.\mathrm{lev}(\tau.\mathrm{pos})$.
--
--   Then stretching $\mathrm{stack}_{Cs}(\tau)$ by $n$ periods at seam $s$ equals stretching it at seam $s'$:
--
--   $$\mathrm{stretchN}_{L, s, n}(\mathrm{stack}_{Cs}(\tau)) = \mathrm{stretchN}_{L, s', n}(\mathrm{stack}_{Cs}(\tau)).$$
--
--   This extends Lemma 3.3 through an inner stack, enabling seam-repositioning rules in multi-corridor guards to check periodicity and ant clearance purely on the base state.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.seam_stack` in `LangtonsAnt.StretchMany` (lines 290–307).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/StretchMany.lean#L290-L307

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
open LangtonsAnt

theorem LangtonsAnt.seam_stack {L : Leveling} {s s' : Int} (hs : s ≤ s') (n : Nat) {τ : State} {Cs : List Layer}
    (ht : All (Transp L (s - 4) s') Cs)
    (hper : ∀ z, s ≤ L.lev z → L.lev z < s' → τ.col z = τ.col (z - L.u))
    (hant : L.lev τ.pos < s ∨ s' ≤ L.lev τ.pos) :
    stretchN L s n (stack Cs τ) = stretchN L s' n (stack Cs τ) := by sorry
