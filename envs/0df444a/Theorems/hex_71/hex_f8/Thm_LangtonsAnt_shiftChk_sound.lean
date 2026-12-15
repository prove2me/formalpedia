-- Prove2me | Theorems.hex_71.hex_f8.Thm_LangtonsAnt_shiftChk_sound
-- name    : LangtonsAnt.shiftChk_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:20.715978+00:00
-- url     : https://prove2.me/theorems/71f8d920-b456-561c-b95f-7f749420eb6f
-- title:
--   Soundness of finite black-cell checking for shifted coloring equality
-- statement:
--   Let $\mathrm{blkF}, \mathrm{blkG} : \mathrm{List}\;\mathrm{Cell}$ be lists containing all black cells of boolean colorings $f, g : \mathrm{Cell} \to \mathrm{Bool}$ respectively (i.e., $f(z) = \mathrm{true} \implies z \in \mathrm{blkF}$ and $g(z) = \mathrm{true} \implies z \in \mathrm{blkG}$), let $v \in \mathbb{Z}^2$ be a shift vector, and let $A : \mathrm{Cell} \to \mathrm{Bool}$ define a region. If `shiftChk blkF blkG f g v A = true`—meaning every $z \in \mathrm{blkF}$ with $A(z)$ satisfies $g(z + v) = \mathrm{true}$, and every $y \in \mathrm{blkG}$ with $A(y - v)$ satisfies $f(y - v) = \mathrm{true}$—then $g$ is the $v$-shift of $f$ throughout $A$:
--
--   $$\forall z \in \mathbb{Z}^2,\; A(z) = \mathrm{true} \implies g(z + v) = f(z).$$
--
--   This is the fundamental finite-to-infinite reduction underlying every periodicity, crossing-covariance, and highway-certificate check.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.shiftChk_sound` in `LangtonsAnt.Checker` (lines 189–209).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Checker.lean#L189-L209

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
open LangtonsAnt

theorem LangtonsAnt.shiftChk_sound {blkF blkG : List Cell} {f g : Cell → Bool} {v : Cell} {A : Cell → Bool}
    (hF : ∀ z, f z = true → z ∈ blkF) (hG : ∀ z, g z = true → z ∈ blkG)
    (h : shiftChk blkF blkG f g v A = true) : ∀ z, A z = true → g (z + v) = f z := by sorry
