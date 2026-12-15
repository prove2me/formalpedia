-- Prove2me | Theorems.hex_63.hex_01.Thm_LangtonsAnt_checkNear3W_sound
-- name    : LangtonsAnt.checkNear3W_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:58.465827+00:00
-- url     : https://prove2.me/theorems/6301a1c0-81f6-5bdb-aede-f6f9dc02bcef
-- title:
--   Depth-$2$ soundness of the line-parameterized near first-cell verifier
-- statement:
--   Let $\mathrm{ok} : \mathrm{Line} \to \mathrm{Bool}$ satisfy $\mathrm{LineSound}\;\mathrm{ok}$, let $\mathrm{oracle} : \mathrm{Box} \to \mathrm{List}\;\mathbb{Z}$, and let $t \in \mathbb{N}$. If $\mathrm{checkNear3W}\;\mathrm{ok}\;\mathrm{oracle}\;t = \mathrm{true}$ and $\forall s < t,\; \mathrm{bpos}\;s \ne \mathrm{bpos}\;t$, then
--
--   $$\mathrm{Closed}\;2\;[\mathrm{bpos}\;t]\;(t + 1).$$
--
--   This generalizes near first-cell soundness to any sound line verifier, covering both `checkNear3` and `checkNear3q`.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.FastLines` (lines 251–260).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/FastLines.lean#L251-L260

import Definitions.hex_a6.hex_b4.Def_LangtonsAnt_FastLines
open LangtonsAnt

theorem LangtonsAnt.checkNear3W_sound {ok : Line → Bool} (hok : LineSound ok) {oracle : Box → List Int} {t : Nat}
    (h : checkNear3W ok oracle t = true) (hfirst : ∀ s, s < t → bpos s ≠ bpos t) :
    Closed 2 [bpos t] (t + 1) := by sorry
