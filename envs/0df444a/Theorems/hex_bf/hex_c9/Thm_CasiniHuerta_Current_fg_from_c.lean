-- Prove2me | Theorems.hex_bf.hex_c9.Thm_CasiniHuerta_Current_fg_from_c
-- name    : CasiniHuerta.Current.fg_from_c
-- status  : Proved
-- author  : @naimengye
-- created : 2026-11-25T18:31:15.489479+00:00
-- url     : https://prove2.me/theorems/bfc953de-5edb-52ea-8733-f579d55ee872
-- title:
--   Eqs. (22)–(23) — $F$ and $G$ in terms of $C$; the constraints say exactly that $C$ is positive and decreasing
-- statement:
--   Let $D\ge2$, let $F, G$ be differentiable on $(0,\infty)$ and $C = G - F$.
--
--   1. The conservation equation (16) holds on $(0,\infty)$ if and only if for every $l>0$
--   $$F = -\frac{l\,C'}{D-1} + C, \qquad (22)\qquad\qquad G = -\frac{l\,C'}{D-1} + 2C. \qquad (23)$$
--   2. All the constraints — (16), $2F\ge G\ge0$ (18) and $C\ge0$ (21) on $(0,\infty)$ — hold if and only if (22) and (23) hold and $C$ is positive and decreasing: $C(l)\ge0$ and $C'(l)\le0$ for every $l>0$.
--   3. Conversely, for every $C$ differentiable on $(0,\infty)$ with $C\ge0$ and $C'\le0$ there, the functions $F, G$ defined by (22)–(23) satisfy (16), (18) and (21), and $G - F = C$.
--
--   So an extensive theory is described by a single positive decreasing function $C(l)$, which is the input of the explicit solution (27).
--
--   Differences from the source:
--   - generalization: from (16) we have (22), (23); all the constraints are summarized by C being positive and decreasing → (16) ⟺ (22) ∧ (23); the constraints ⟺ (22), (23), C ≥ 0, C' ≤ 0; and every C ≥ 0 with C' ≤ 0 yields F, G satisfying all constraints; reason: the paper states the forward direction and summarizes the equivalence informally; the stated equivalences specialize to it
--   - encoding: F, G, C differentiated freely → F, G (and C in clause 3) differentiable at every l > 0; reason: derivatives are otherwise undefined
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 5 (PDF 5), Eqs. (22)–(23) and the following sentence

import Mathlib
import Definitions.hex_cc.hex_d1.Def_CasiniHuerta_Current_cFunction

namespace CasiniHuerta.Current

/-- arXiv:0812.1773v2, Eqs. (22)–(23), p. 5 (PDF 5). Let `D ≥ 2`, `F, G` differentiable on
`(0, ∞)` and `C = G - F`.
1. (16) holds on `(0, ∞)` if and only if, for every `l > 0`,
   `F(l) = -(D-1)⁻¹ l C'(l) + C(l)` (22) and `G(l) = -(D-1)⁻¹ l C'(l) + 2C(l)` (23).
2. All the constraints — (16), `2F ≥ G ≥ 0` (18) and `C ≥ 0` (21) on `(0, ∞)` — hold if and only
   if (22), (23) hold and `C` is positive and decreasing: `C(l) ≥ 0`, `C'(l) ≤ 0` for `l > 0`.
3. Conversely, for every `C` differentiable on `(0, ∞)` with `C ≥ 0` and `C' ≤ 0` there, the
   functions `F, G` defined by (22)–(23) satisfy (16), (18) and (21), and `G - F = C`. -/
theorem fg_from_c (D : ℕ) (hD : 2 ≤ D) (F G : ℝ → ℝ)
    (hF : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ F l) (hG : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ G l) :
    (ConservationODE D F G ↔
      ∀ l : ℝ, 0 < l → F l = fOfC D (cFunction F G) l ∧ G l = gOfC D (cFunction F G) l) ∧
    ((ConservationODE D F G ∧ (∀ l : ℝ, 0 < l → G l ≤ 2 * F l ∧ 0 ≤ G l) ∧
        ∀ l : ℝ, 0 < l → 0 ≤ cFunction F G l) ↔
      ((∀ l : ℝ, 0 < l → F l = fOfC D (cFunction F G) l ∧ G l = gOfC D (cFunction F G) l) ∧
        ∀ l : ℝ, 0 < l → 0 ≤ cFunction F G l ∧ deriv (cFunction F G) l ≤ 0)) ∧
    (∀ C : ℝ → ℝ, (∀ l : ℝ, 0 < l → DifferentiableAt ℝ C l) →
      (∀ l : ℝ, 0 < l → 0 ≤ C l ∧ deriv C l ≤ 0) →
      ConservationODE D (fOfC D C) (gOfC D C) ∧
      (∀ l : ℝ, 0 < l → gOfC D C l ≤ 2 * fOfC D C l ∧ 0 ≤ gOfC D C l) ∧
      (∀ l : ℝ, 0 < l → cFunction (fOfC D C) (gOfC D C) l = C l ∧
        0 ≤ cFunction (fOfC D C) (gOfC D C) l)) := by sorry

end CasiniHuerta.Current
