-- Prove2me | Theorems.hex_6f.hex_b8.Thm_LangtonsAnt_loopLV_sound
-- name    : LangtonsAnt.loopLV_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:09.673995+00:00
-- url     : https://prove2.me/theorems/6fb80262-cc41-573a-8be7-b1c70aed4a1b
-- title:
--   Soundness of the timed multi-stretch visit-list loop
-- statement:
--   Let $w : \mathrm{Drift}$, $\mathrm{final} \in \mathbb{N}$, $\nu : \mathbb{N} \to \mathbb{N}$, $\sigma : \mathrm{State}$, $\mathrm{As}_0 : \mathrm{List}\; \mathrm{Layer}$, and $V : \mathrm{Cell} \to \mathrm{Prop}$. For all $\mathrm{fuel}, B \in \mathbb{N}$, computable state $c : \mathrm{CSt}$, stretch list $cs : \mathrm{List}\; \mathrm{Spec}$, indexed rules $\mathrm{evs} : \mathrm{List}\; (\mathbb{N} \times \mathrm{EvQ})$, output entries $L : \mathrm{List}\; \mathrm{Entry}$, crossing records $\mathrm{ids} : \mathrm{List}\; (\mathbb{N} \times \mathbb{N})$, and clocks $k, K \in \mathbb{N}$, suppose:
--
--   1. `loopLV w final fuel B c cs evs = some (L, ids)`,
--   2. $\forall z \in \mathbb{Z}^2,\; \mathrm{Listed}\; \nu\; L\; z \implies V(z)$, and
--   3. $\mathrm{Reached}\; \sigma\; \mathrm{As}_0\; V\; k\; c.\mathrm{abs}\; (\mathrm{layers}\; \nu\; cs)\; K$.
--
--   Then $\mathrm{GoalLV}\; w\; \nu\; \sigma\; \mathrm{As}_0\; V\; B\; \mathrm{final}\; k\; K\; \mathrm{ids}$ holds: there exist $n \in \mathbb{N}$, $\tau : \mathrm{State}$, $cs' : \mathrm{List}\; \mathrm{Spec}$, and $r : \mathrm{Strip}$ with $B + n = \mathrm{final}$, $\mathrm{Reached}\; \sigma\; \mathrm{As}_0\; V\; (k + P \cdot n)\; \tau\; (\mathrm{layers}\; \nu\; cs')\; (K + \mathrm{ins}\; \nu\; \mathrm{ids})$, a one-sided period-$P$ highway certificate on $(w, r)$ at $\tau$, and $\forall i < P,\; \forall m \in \mathbb{N},\; V(\mathrm{mvs}\; (\mathrm{layers}\; \nu\; cs')\; (\mathrm{run}\; i\; \tau).\mathrm{pos} + m \cdot w.\mathrm{vec})$.
--
--   This proves that the main block loop of `listFrom` reaches the final highway certificate with exact base and inserted step counts while covering both intermediate blocks and the final highway.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.loopLV_sound` in module `LangtonsAnt.ListsMany` (lines 565–635).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/ListsMany.lean#L565-L635

import Definitions.hex_34.hex_0b.Def_LangtonsAnt_ListsMany
open LangtonsAnt

theorem LangtonsAnt.loopLV_sound (w : Drift) (final : Nat) (ν : Nat → Nat) {σ : State} {As₀ : List Layer}
    {V : Cell → Prop} :
    ∀ (fuel B : Nat) (c : CSt) (cs : List Spec) (evs : List (Nat × EvQ)) (L : List Entry)
      (ids : List (Nat × Nat)) (k K : Nat),
      loopLV w final fuel B c cs evs = some (L, ids) → (∀ z, Listed ν L z → V z) →
      Reached σ As₀ V k c.abs (layers ν cs) K → GoalLV w ν σ As₀ V B final k K ids := by sorry
