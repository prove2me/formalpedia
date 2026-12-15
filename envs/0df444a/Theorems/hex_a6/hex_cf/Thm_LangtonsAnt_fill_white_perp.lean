-- Prove2me | Theorems.hex_a6.hex_cf.Thm_LangtonsAnt_fill_white_perp
-- name    : LangtonsAnt.fill_white_perp
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:04.625208+00:00
-- url     : https://prove2.me/theorems/a6cf8afd-1cae-533d-ad5e-0141dd57b583
-- title:
--   White outer fill strip survives a perpendicular inner stretch
-- statement:
--   Let $L_1, L_2 : \mathrm{Leveling}$ satisfy $\mathrm{Perp}(L_1, L_2)$, let $a, b \in \mathbb{Z}$, $n \in \mathbb{N}$, and $\sigma : \mathrm{State}$. Suppose the inner fill strip $[b - 4, b)$ of $L_2$ and the outer fill strip $[a - 4, a)$ of $L_1$ are both white in $\sigma$: $\forall z,\; b - 4 \le L_2.\mathrm{lev}(z) < b \implies \sigma.\mathrm{col}(z) = \mathrm{false}$ and $\forall z,\; a - 4 \le L_1.\mathrm{lev}(z) < a \implies \sigma.\mathrm{col}(z) = \mathrm{false}$. Then the outer fill strip remains white after the inner stretch:
--
--   $$\forall y \in \mathbb{Z}^2,\; a - 4 \le L_1.\mathrm{lev}(y) < a \implies (\mathrm{stretchN}(L_2, b, n, \sigma)).\mathrm{col}(y) = \mathrm{false}.$$
--
--   This discharges the outer white-fill hypothesis of `stretch2_black_iff` for perpendicular two-parameter families.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 1972–1989).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L1972-L1989

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.fill_white_perp {L₁ L₂ : Leveling} (h : Perp L₁ L₂) (a b : Int) (n : Nat) (σ : State)
    (hw₂ : ∀ z, b - 4 ≤ L₂.lev z → L₂.lev z < b → σ.col z = false)
    (hw₁ : ∀ z, a - 4 ≤ L₁.lev z → L₁.lev z < a → σ.col z = false) :
    ∀ y, a - 4 ≤ L₁.lev y → L₁.lev y < a → (stretchN L₂ b n σ).col y = false := by sorry
