-- Prove2me | Theorems.hex_50.hex_ef.Thm_FullHolant_Supplement_eq_F_37_38
-- name    : FullHolant.Supplement.eq_F_37_38
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:09:13.188849+00:00
-- url     : https://prove2.me/theorems/50ef0b23-dc9b-50c1-b585-c0730c9059f5
-- title:
--   Eqs. (F.37)–(F.38) — normalizing ARS binary factors by attachment
-- statement:
--   For $z \in \mathbb{C}$, let
--
--   $$B(z) = \begin{pmatrix} 0 & z \\ \bar z & 0 \end{pmatrix}, \qquad X = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}.$$
--
--   These are the binary factors with arrow-reversal symmetry that occur in the mountain analysis at height at least four. Attaching the first variable of $B(z)$ to a variable through an $X$-edge acts on that variable by $B(z)^{\mathsf T} X$. Then:
--
--   1. $B(z)^{\mathsf T} X = \operatorname{diag}(\bar z, z)$;
--   2. $B(z)^{\mathsf T} X\, B(z) = |z|^2 X$;
--   3. for $z, w \neq 0$, the following are equivalent:
--   $$B(z)^{\mathsf T} X B(w) \doteq X \iff w/z \in \mathbb{R}^\times \iff B(w) \doteq B(z),$$
--   where $\doteq$ means equality up to a nonzero complex scalar.
--
--   Item 1 shows that the attachment is an invertible diagonal map, so it preserves supports and nonzero endpoints. Item 3 is the criterion for preserving a previously normalized contraction when further consistently oriented factors are attached.
--
--   **Formalization Note.** Matrices are indexed by `Bool`, with `false` as the first row and column. $X$ is the published `matX`, and $\bar z$ is `starRingEnd ℂ z`. The condition $w/z \in \mathbb{R}^\times$ is stated as $w = r z$ for a nonzero real $r$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, §F.9.1, Equations (F.37) and (F.38) and the sentence after (F.38), p.F-60 (PDF p.78).

import Mathlib
import Definitions.hex_71.hex_d5.Def_FullHolant_KMatrix

set_option autoImplicit false

namespace FullHolant.Supplement

open FullHolant

/-- **Eqs. (F.37)–(F.38).** For `B(z) = (0 z; z̄ 0)`: `B(z)ᵀX = diag(z̄, z)`, `B(z)ᵀXB(z) = |z|²X`,
and for nonzero `z, w`: `B(z)ᵀXB(w)` is a nonzero multiple of `X` iff `w/z` is real iff `B(w)` is a
nonzero multiple of `B(z)`. -/
theorem eq_F_37_38 (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    (Matrix.of fun i j : Bool => if i = j then 0 else if i then (starRingEnd ℂ) z else z).transpose * matX =
        Matrix.diagonal (fun i : Bool => if i then z else (starRingEnd ℂ) z) ∧
    (Matrix.of fun i j : Bool => if i = j then 0 else if i then (starRingEnd ℂ) z else z).transpose * matX *
        (Matrix.of fun i j : Bool => if i = j then 0 else if i then (starRingEnd ℂ) z else z) =
      ((Complex.normSq z : ℝ) : ℂ) • matX ∧
    ((∃ c : ℂ, c ≠ 0 ∧
        (Matrix.of fun i j : Bool => if i = j then 0 else if i then (starRingEnd ℂ) z else z).transpose * matX *
          (Matrix.of fun i j : Bool => if i = j then 0 else if i then (starRingEnd ℂ) w else w) = c • matX) ↔
      ∃ r : ℝ, r ≠ 0 ∧ w = r * z) ∧
    ((∃ r : ℝ, r ≠ 0 ∧ w = r * z) ↔
      ∃ c : ℂ, c ≠ 0 ∧
        (Matrix.of fun i j : Bool => if i = j then 0 else if i then (starRingEnd ℂ) w else w) =
          c • (Matrix.of fun i j : Bool => if i = j then 0 else if i then (starRingEnd ℂ) z else z)) := by sorry

end FullHolant.Supplement
