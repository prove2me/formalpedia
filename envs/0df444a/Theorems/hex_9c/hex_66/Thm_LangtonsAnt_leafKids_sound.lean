-- Prove2me | Theorems.hex_9c.hex_66.Thm_LangtonsAnt_leafKids_sound
-- name    : LangtonsAnt.leafKids_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:40.094593+00:00
-- url     : https://prove2.me/theorems/9c66fc26-8415-5132-96cf-61e4613d048a
-- title:
--   Soundness of guarded box-leaf child generation
-- statement:
--   Let $r, k \in \mathbb{N}$, $B : \mathrm{Box}$, $l : \mathrm{Line}$, $us : \mathrm{List}\;\mathrm{Use}$, and $\mathrm{kids} : \mathrm{List}\;\mathrm{Box}$. Suppose $\mathrm{leafFits}\;k\;B\;l\;us = \mathrm{true}$, $\mathrm{leafKids}\;k\;B\;l\;us = \mathrm{some}\;\mathrm{kids}$, and every child box $K \in \mathrm{kids}$ satisfies
--
--   $$\forall \rho\;t,\; \mathrm{FirstAt}\;(\mathrm{boxAt}\;K\;\rho)\;t \implies \mathrm{Closed}\;r\;(\mathrm{boxAt}\;K\;\rho)\;(t + 1).$$
--
--   Then the parent box $B$ is closed to depth $r + 1$ after every first contact with its head cell:
--
--   $$\forall \nu\;t,\; \mathrm{FirstAt}\;(\mathrm{boxAt}\;B\;\nu)\;t \implies \mathrm{Closed}\;(r + 1)\;(\mathrm{boxAt}\;B\;\nu)\;(t + 1).$$
--
--   This is the main soundness interface for expanding a guarded box leaf one contact deeper in recursive contact-chain coverings.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Kids` (lines 458–496).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Kids.lean#L458-L496

import Definitions.hex_86.hex_06.Def_LangtonsAnt_Kids
open LangtonsAnt

theorem LangtonsAnt.leafKids_sound {r k : Nat} {B : Box} {l : Line} {us : List Use} {kids : List Box}
    (hfit : leafFits k B l us = true) (hk : leafKids k B l us = some kids)
    (hkids : ∀ K, K ∈ kids → ∀ ρ t, FirstAt (boxAt K ρ) t → Closed r (boxAt K ρ) (t + 1)) :
    ∀ ν t, FirstAt (boxAt B ν) t → Closed (r + 1) (boxAt B ν) (t + 1) := by sorry
