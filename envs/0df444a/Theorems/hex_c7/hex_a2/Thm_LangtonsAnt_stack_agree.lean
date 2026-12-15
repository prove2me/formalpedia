-- Prove2me | Theorems.hex_c7.hex_a2.Thm_LangtonsAnt_stack_agree
-- name    : LangtonsAnt.stack_agree
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:05.898294+00:00
-- url     : https://prove2.me/theorems/c7a29ac8-0802-5737-bef1-7c85458c03b7
-- title:
--   Rigid translation of a stacked state on a one-sided region
-- statement:
--   Let $R : \mathrm{Cell} \to \mathrm{Prop}$ be a region containing the ant of state $\tau$ ($R(\tau.\mathrm{pos})$), and let $As$ be a list of layers satisfying `Stacked As` and `Sided R As` (for every layer $A \in As$, either $A.L.\mathrm{lev}(z) < A.s$ for all $z \in R$ or $A.s \le A.L.\mathrm{lev}(z)$ for all $z \in R$). Then there exists a single translation vector $a \in \mathbb{Z}^2$ such that
--
--   $$\left(\forall z,\; R(z) \implies \mathrm{mvs}_{As}(z) = z + a\right) \;\land\; \mathrm{Agree}\!\left(\lambda z.\, R(z - a),\; \mathrm{shift}_a(\tau),\; \mathrm{stack}_{As}(\tau)\right).$$
--
--   This shows that a stacked stretch acts as a pure spatial shift on any region separated from all seams, enabling highway certificates on $\tau$ to transfer to $\mathrm{stack}_{As}(\tau)$.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.stack_agree` in `LangtonsAnt.StretchMany` (lines 792–837).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/StretchMany.lean#L792-L837

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
open LangtonsAnt

theorem LangtonsAnt.stack_agree {R : Cell → Prop} {τ : State} (hant : R τ.pos) :
    ∀ {As : List Layer}, Stacked As → Sided R As →
      ∃ a : Cell, (∀ z, R z → mvs As z = z + a) ∧ Agree (fun z => R (z - a)) (shift a τ) (stack As τ) := by sorry
