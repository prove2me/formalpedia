-- Prove2me | Theorems.hex_8d.hex_7e.Thm_LangtonsAnt_cellOf_injective
-- name    : LangtonsAnt.cellOf_injective
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:38.477208+00:00
-- url     : https://prove2.me/theorems/8d7ec098-d4b4-5bdb-8ee5-ef9d0d4d4430
-- title:
--   Injectivity of the bitmask key-to-cell encoding
-- statement:
--   Let $k, k' \in \mathbb{N}$ be two bitmask keys such that $\mathrm{cellOf}(k) = \mathrm{cellOf}(k')$, where $\mathrm{cellOf}(k) = ((k \bmod 128) - 64,\; \lfloor k / 128 \rfloor - (k \bmod 128)) \in \mathbb{Z}^2$. Then $k = k'$:
--
--   $$\mathrm{cellOf}(k) = \mathrm{cellOf}(k') \implies k = k'.$$
--
--   Injectivity confirms that distinct bit indices in the computable natural-number grid represent distinct lattice cells, allowing key inequalities to certify cell inequalities such as minimality of the blank-grid highway onset.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Bitmask` (lines 48–49).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Bitmask.lean#L48-L49

import Definitions.hex_b5.hex_fe.Def_LangtonsAnt_Bitmask
open LangtonsAnt

theorem LangtonsAnt.cellOf_injective {k k' : Nat} (h : cellOf k = cellOf k') : k = k' := by sorry
