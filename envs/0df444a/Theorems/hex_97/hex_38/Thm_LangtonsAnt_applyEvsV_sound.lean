-- Prove2me | Theorems.hex_97.hex_38.Thm_LangtonsAnt_applyEvsV_sound
-- name    : LangtonsAnt.applyEvsV_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:14.437773+00:00
-- url     : https://prove2.me/theorems/973840a7-0e64-5ca9-bb67-0ac11eadd7f3
-- title:
--   Soundness of applying timed multi-stretch block rules with visit entries
-- statement:
--   Let $c : \mathrm{CSt}$ and $b : \mathrm{Block}$ satisfy `hb : b.Ok c.abs`, let $\nu : \mathbb{N} \to \mathbb{N}$, $\sigma : \mathrm{State}$, $\mathrm{As}_0 : \mathrm{List}\; \mathrm{Layer}$, $V : \mathrm{Cell} \to \mathrm{Prop}$, and $k, B \in \mathbb{N}$. For every list of arbitrary-length guard rules $\mathrm{evs} : \mathrm{List}\; \mathrm{EvQ}$, stretch lists $cs, cs' : \mathrm{List}\; \mathrm{Spec}$, entry list $L : \mathrm{List}\; \mathrm{Entry}$, crossing-record list $\mathrm{ids} : \mathrm{List}\; (\mathbb{N} \times \mathbb{N})$, and inserted-step count $K \in \mathbb{N}$, suppose:
--
--   1. `applyEvsV c b B evs cs = some (cs', L, ids)`,
--   2. $\forall z \in \mathbb{Z}^2,\; \mathrm{Listed}\; \nu\; L\; z \implies V(z)$, and
--   3. $\mathrm{Reached}\; \sigma\; \mathrm{As}_0\; V\; k\; c.\mathrm{abs}\; (\mathrm{layers}\; \nu\; cs)\; K$.
--
--   Then the `Reached` invariant holds for the updated stretch list $cs'$ with inserted steps $K + \mathrm{ins}\; \nu\; \mathrm{ids}$:
--
--   $$\mathrm{Reached}\; \sigma\; \mathrm{As}_0\; V\; k\; c.\mathrm{abs}\; (\mathrm{layers}\; \nu\; cs')\; (K + \mathrm{ins}\; \nu\; \mathrm{ids}).$$
--
--   This certifies that every seam move and arbitrary-length forward or backward crossing applied at block $B$ preserves the `Reached` clock invariant and soundly records all inserted-block positions in $L$.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.applyEvsV_sound` in module `LangtonsAnt.ListsMany` (lines 504–527).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/ListsMany.lean#L504-L527

import Definitions.hex_34.hex_0b.Def_LangtonsAnt_ListsMany
open LangtonsAnt

theorem LangtonsAnt.applyEvsV_sound {c : CSt} {b : Block} (hb : b.Ok c.abs) (ν : Nat → Nat) {σ : State} {As₀ : List Layer}
    {V : Cell → Prop} {k B : Nat} :
    ∀ (evs : List EvQ) (cs cs' : List Spec) (L : List Entry) (ids : List (Nat × Nat)) (K : Nat),
      applyEvsV c b B evs cs = some (cs', L, ids) → (∀ z, Listed ν L z → V z) →
      Reached σ As₀ V k c.abs (layers ν cs) K → Reached σ As₀ V k c.abs (layers ν cs') (K + ins ν ids) := by sorry
