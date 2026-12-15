-- Prove2me | Theorems.hex_5b.hex_0c.Thm_LangtonsAnt_coverList_sound
-- name    : LangtonsAnt.coverList_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:51.987837+00:00
-- url     : https://prove2.me/theorems/5b0c2ed6-fa8d-57ad-8484-45a5f6bf2146
-- title:
--   Soundness of sequential covering for a list of tagged families
-- statement:
--   Let $\mathrm{fams} : \mathrm{List}\;(\mathrm{Fam} \times \mathrm{Bool})$ be a list of families each tagged with a boolean indicating whether it has two parameters (`true`) or one parameter with $b = 0$ (`false`), and let $\mathrm{toks}, \mathrm{rest} : \mathrm{List}\;\mathbb{Z}$. If `coverList fams toks = some rest`, then every entry $p \in \mathrm{fams}$ satisfies `Covered p.1 p.2` (all members `(a, b)` are `Good` if $p.2 = \mathrm{true}$, and all `(a, 0)` are `Good` if $p.2 = \mathrm{false}$).
--
--   This threads a single untrusted token list across an arbitrary batch of one- and two-parameter families.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.coverList_sound` in `LangtonsAnt.CoverFamilies` (lines 730–742).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverFamilies.lean#L730-L742

import Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies
open LangtonsAnt

theorem LangtonsAnt.coverList_sound : ∀ (fams : List (Fam × Bool)) (toks rest : List Int),
    coverList fams toks = some rest → ∀ p, p ∈ fams → Covered p.1 p.2 := by sorry
