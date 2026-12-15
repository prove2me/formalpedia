-- Prove2me | Theorems.hex_b1.hex_80.Thm_LangtonsAnt_member1_eq
-- name    : LangtonsAnt.member1_eq
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:35.802747+00:00
-- url     : https://prove2.me/theorems/b180a4f4-2a1e-5c22-97ed-4038425c0d62
-- title:
--   Identification of one-stretch states with explicit one-parameter family members
-- statement:
--   Let $d : \mathrm{Drift}$, $\mathrm{seam} \in \mathbb{Z}$ with $0 < \mathrm{seam}$, $\mathrm{cells} : \mathrm{List}\;\mathrm{Cell}$, and $n \in \mathbb{N}$. Suppose no cell in $\mathrm{cells}$ lies in the fill band $[\mathrm{seam} - 4, \mathrm{seam})$: $\forall z \in \mathrm{cells},\; \neg(\mathrm{seam} - 4 \le d.\mathrm{lev}(z) < \mathrm{seam})$. Then stretching `ofCells cells` by $n$ periods at $\mathrm{seam}$ equals `member1 d seam cells n` (the state with black cells `cells.map (moveCell d.lvl seam n)`):
--
--   $$\mathrm{stretchN}_{d.\mathrm{lvl}, \mathrm{seam}, n}(\mathrm{ofCells}(\mathrm{cells})) = \mathrm{member1}(d, \mathrm{seam}, \mathrm{cells}, n).$$
--
--   This connects abstract single-corridor stretching to concrete one-parameter families of black-cell configurations.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.member1_eq` in `LangtonsAnt.Checker` (lines 690–717).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Checker.lean#L690-L717

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
open LangtonsAnt

theorem LangtonsAnt.member1_eq (d : Drift) (seam : Int) (cells : List Cell) (n : Nat) (hs : 0 < seam)
    (hw : ∀ z, z ∈ cells → ¬ (seam - 4 ≤ d.lev z ∧ d.lev z < seam)) :
    stretchN d.lvl seam n (ofCells cells) = member1 d seam cells n := by sorry
