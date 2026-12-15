-- Prove2me | Theorems.hex_a5.hex_50.Thm_LangtonsAnt_closeStateW_sound
-- name    : LangtonsAnt.closeStateW_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:39.694962+00:00
-- url     : https://prove2.me/theorems/a5506317-9846-5b21-bc48-3d7509751344
-- title:
--   Depth-inductive soundness of parameterized single-state closure
-- statement:
--   Let $r \in \mathbb{N}$, let $\mathrm{near} : \mathrm{List}\;\mathrm{Cell} \to \mathbb{N} \to \mathrm{CSt} \to \mathrm{Std.HashSet}\;\mathrm{Cell} \to \mathrm{Bool}$ satisfy $\forall \zeta,\; \mathrm{NearSound}\;r\;\zeta\;(\mathrm{near}\;\zeta)$, and let $g : \mathrm{Box} \to \mathrm{Bool}$ satisfy $\mathrm{BoxSound}\;r\;g$. Then the single-state closure combinator $\mathrm{closeStateW}\;\mathrm{near}\;g$ satisfies
--
--   $$\mathrm{StateSound}\;(r + 1)\;(\mathrm{closeStateW}\;\mathrm{near}\;g).$$
--
--   This provides the inductive step closing a single configuration to depth $r + 1$ by splitting all subsequent first contacts into a finite near prefix checked by `near` and periodic highway families checked by `g`.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.CloseState` (lines 182–259).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CloseState.lean#L182-L259

import Definitions.hex_5c.hex_8c.Def_LangtonsAnt_CloseState
open LangtonsAnt

theorem LangtonsAnt.closeStateW_sound {r : Nat} {near : List Cell → Nat → CSt → Std.HashSet Cell → Bool} {g : Box → Bool}
    (hnear : ∀ ζ, NearSound r ζ (near ζ)) (hg : BoxSound r g) : StateSound (r + 1) (closeStateW near g) := by sorry
