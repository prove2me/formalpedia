-- Prove2me | Theorems.hex_71.hex_cf.Thm_LangtonsAnt_chainLists_sound
-- name    : LangtonsAnt.chainLists_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:24.722127+00:00
-- url     : https://prove2.me/theorems/71cf5522-4465-5baf-a288-196b6bec1753
-- title:
--   Soundness of pre- and post-contact visited-cell lists for guarded families
-- statement:
--   Let $ds : \mathrm{List}\;(\mathrm{SDrift} \times \mathbb{Z})$ specify initial stretches, $\mathrm{cells} : \mathrm{List}\;\mathrm{Cell}$ be the base black cells, $w : \mathrm{Drift}$ the final highway drift, $\mathrm{final} \in \mathbb{N}$ the certificate block index, $evs : \mathrm{List}\;(\mathbb{N} \times \mathrm{EvQ})$ the timed guard rules, $tb \in \mathbb{N}$ a base-run time, and $CL : \mathrm{ChainL}$ such that $\mathrm{chainLists}\;ds\;\mathrm{cells}\;w\;\mathrm{final}\;evs\;tb = \mathrm{some}\;CL$. For every parameter assignment $\nu : \mathbb{N} \to \mathbb{N}$, writing $\sigma_\nu = \mathrm{memberL}\;\nu\;(\mathrm{specs0}\;0\;ds)\;\mathrm{cells}$ and $T(\nu) = tb + \mathrm{ins}\;\nu\;CL.\mathrm{pre}$, all five properties hold:
--
--   1. $\mathrm{ReachesHighway}\;w\;\sigma_\nu$;
--   2. $\forall t < T(\nu),\; \mathrm{Listed}\;\nu\;(CL.\mathrm{steps} \mathbin{+\!\!+} CL.\mathrm{cross})\;(\mathrm{run}\;t\;\sigma_\nu).\mathrm{pos}$;
--   3. $\forall e \in CL.\mathrm{steps},\; \exists t < T(\nu),\; (\mathrm{run}\;t\;\sigma_\nu).\mathrm{pos} = e.\mathrm{at}\;\nu\;0$;
--   4. $\forall t \ge T(\nu),\; \mathrm{Listed}\;\nu\;CL.\mathrm{post}\;(\mathrm{run}\;t\;\sigma_\nu).\mathrm{pos}$;
--   5. $(\mathrm{run}\;T(\nu)\;\sigma_\nu).\mathrm{pos} = \mathrm{moveBy}\;\nu\;CL.\mathrm{specs}\;(\mathrm{run}\;tb\;(\mathrm{ofCells}\;\mathrm{cells})).\mathrm{pos}$.
--
--   This supplies the complete pre-contact and post-contact footprint decomposition of a multi-stretch family used to expand guarded leaf boxes in contact-chain coverings.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.ChainLists` (lines 189–344).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/ChainLists.lean#L189-L344

import Definitions.hex_bf.hex_af.Def_LangtonsAnt_ChainLists
open LangtonsAnt

theorem LangtonsAnt.chainLists_sound {ds : List (SDrift × Int)} {cells : List Cell} {w : Drift} {final : Nat}
    {evs : List (Nat × EvQ)} {tb : Nat} {CL : ChainL}
    (h : chainLists ds cells w final evs tb = some CL) (ν : Nat → Nat) :
    ReachesHighway w (memberL ν (specs0 0 ds) cells) ∧
    (∀ t, t < tb + ins ν CL.pre →
      Listed ν (CL.steps ++ CL.cross) (run t (memberL ν (specs0 0 ds) cells)).pos) ∧
    (∀ e, e ∈ CL.steps → ∃ t, t < tb + ins ν CL.pre ∧
      (run t (memberL ν (specs0 0 ds) cells)).pos = e.at ν 0) ∧
    (∀ t, tb + ins ν CL.pre ≤ t → Listed ν CL.post (run t (memberL ν (specs0 0 ds) cells)).pos) ∧
    (run (tb + ins ν CL.pre) (memberL ν (specs0 0 ds) cells)).pos
      = moveBy ν CL.specs (run tb (ofCells cells)).pos := by sorry
