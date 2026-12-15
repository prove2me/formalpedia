-- Prove2me | Theorems.hex_51.hex_cc.Thm_LangtonsAnt_Reached_after
-- name    : LangtonsAnt.Reached.after
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:09.321561+00:00
-- url     : https://prove2.me/theorems/51cc0f6e-164d-527f-88dc-fc539f52dbea
-- title:
--   Post-certificate trajectory translation for stacked runs
-- statement:
--   Let $\sigma, \tau : \mathrm{State}$, $\mathrm{As}_0, \mathrm{As} : \mathrm{List}\; \mathrm{Layer}$, $V : \mathrm{Cell} \to \mathrm{Prop}$, and $k, K \in \mathbb{N}$ (section variables in scope), and assume $\mathrm{Reached}\; \sigma\; \mathrm{As}_0\; V\; k\; \tau\; \mathrm{As}\; K$. Let $Q \in \mathbb{N}$ with $Q > 0$, $w \in \mathbb{Z}^2$, and $R : \mathrm{Cell} \to \mathrm{Prop}$ satisfy $\mathrm{HighwayCert}\; Q\; w\; R\; \tau$ and $\mathrm{Sided}\; R\; \mathrm{As}$ ($R$ lies on one side of every seam in $\mathrm{As}$). Then there exists a single translation vector $a \in \mathbb{Z}^2$ such that:
--
--   $$\exists a \in \mathbb{Z}^2, \quad \bigl(\forall z \in \mathbb{Z}^2,\; R(z) \implies \mathrm{mvs}\; \mathrm{As}\; z = z + a\bigr) \;\land\; \bigl(\forall j \in \mathbb{N},\; (\mathrm{run}\; (k + K + j)\; (\mathrm{stack}\; \mathrm{As}_0\; \sigma)).\mathrm{pos} = (\mathrm{run}\; j\; \tau).\mathrm{pos} + a\bigr).$$
--
--   This links the timed arrival at a one-sided highway certificate to the exact positions of the stacked run at all subsequent times.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.Reached.after` in module `LangtonsAnt.ListsMany` (lines 148–157).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/ListsMany.lean#L148-L157

import Definitions.hex_34.hex_0b.Def_LangtonsAnt_ListsMany
open LangtonsAnt
variable {σ : State} {As₀ : List Layer} {V : Cell → Prop} {k : Nat} {τ : State} {K : Nat}

theorem LangtonsAnt.Reached.after {As : List Layer} (h : Reached σ As₀ V k τ As K) {Q : Nat} {w : Cell}
    {R : Cell → Prop} (hQ : 0 < Q) (c : HighwayCert Q w R τ) (hside : Sided R As) :
    ∃ a, (∀ z, R z → mvs As z = z + a) ∧
      ∀ j, (run (k + K + j) (stack As₀ σ)).pos = (run j τ).pos + a := by sorry
