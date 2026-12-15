-- Prove2me | Theorems.hex_59.hex_1a.Thm_LangtonsAnt_Side_through
-- name    : LangtonsAnt.Side.through
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:08.277772+00:00
-- url     : https://prove2.me/theorems/591a4354-c8f1-5bef-bdf8-7bbc0e2f03b8
-- title:
--   Persistence of the outer-layer side condition through a transparent inner stack
-- statement:
--   Let $LB$ be a leveling, $b \in \mathbb{Z}$ a seam, $u \in \mathbb{Z}^2$ a vector, $P \in \mathbb{N}$, $\tau$ a state, and $Cs$ a list of inner layers. Suppose `Side LB b u P τ` holds, every layer in $Cs$ is transparent for $LB$ on $[b - 4, b)$ (`All (Transp LB (b - 4) b) Cs`), and the inner stack commutes with the first $P$ steps from $\tau$, i.e., $\mathrm{run}_i(\mathrm{stack}_{Cs}(\tau)) = \mathrm{stack}_{Cs}(\mathrm{run}_i(\tau))$ for all $i \le P$. Then `Side LB b u P (stack Cs τ)` holds.
--
--   This transfers outer-layer side conditions from the base state to a partially stacked state during inner crossings.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.Side.through` in `LangtonsAnt.StretchMany` (lines 418–433).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/StretchMany.lean#L418-L433

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
open LangtonsAnt

theorem LangtonsAnt.Side.through {LB : Leveling} {b : Int} {u : Cell} {P : Nat} {τ : State} {Cs : List Layer}
    (h : Side LB b u P τ) (ht : All (Transp LB (b - 4) b) Cs)
    (hrun : ∀ i, i ≤ P → run i (stack Cs τ) = stack Cs (run i τ)) :
    Side LB b u P (stack Cs τ) := by sorry
