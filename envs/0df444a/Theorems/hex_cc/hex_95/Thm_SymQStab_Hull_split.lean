-- Prove2me | Theorems.hex_cc.hex_95.Thm_SymQStab_Hull_split
-- name    : SymQStab.Hull.split
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T07:54:08.638243+00:00
-- url     : https://prove2.me/theorems/cc956c15-1977-5b57-b63a-9c6418c2b5d5
-- title:
--   The splitting lemma of the convex-hull argument
-- statement:
--   ## The splitting lemma of the convex-hull argument
--
--   **Mechanism lemma.** Let $f$ be a balanced function on $\{-1,1\}^N$ with values in $[-1,1]$, and suppose that $f$ has at least two *fractional points*, i.e. at least two points $x$ with $|f(x)| < 1$. Then there are balanced bounded functions $f_1, f_2$ and numbers $a, b > 0$ with $a + b = 1$ such that
--
--   $$f = a\, f_1 + b\, f_2, \qquad \mathrm{card}\,\mathrm{Frac}(f_i) < \mathrm{card}\,\mathrm{Frac}(f) \quad (i = 1,2),$$
--
--   where $\mathrm{Frac}(f) = \{x : |f(x)| < 1\}$ is the set of fractional points of $f$.
--
--   The move is to take two distinct fractional points $x, y$ and to slide the pair $(f(x), f(y))$ along the line $e_x - e_y$ until one of the two reaches the boundary of $[-1,1]$. The two endpoints $t_- < 0 < t_+$ of the admissible interval give the two summands, with $a = t_+/(t_+ - t_-)$ and $b = -t_-/(t_+ - t_-)$. Because the perturbation $f + t(e_x - e_y)$ leaves the sum $\sum_x f(x)$ unchanged, both summands stay balanced; because each endpoint drives one of the two fractional values to $\pm 1$, the number of fractional points strictly drops.
--
--   This is the only genuinely non-trivial step of the convex-hull lifting argument of Section 4.1, and it is what makes an induction on the number of fractional points possible: the induction base is the Boolean case, where there are no fractional points at all.
--
--   The upstream donor is `QStab.Hull.exists_split` (`QStab/Stage1/Hull.lean:164`), whose perturbation is `Hull.pert` (`QStab/Stage1/Hull.lean:109`).
--
--   Formalization note: the module `Definitions.Def_SymQStabHull` carries `SymQStab.Hull.fracPts` (the fractional points) and `SymQStab.Hull.pert` (the perturbation); the balance-preservation lemma is proved here against the platform primitive `expect` (upstream states it against its own average `E`).
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Definitions.hex_8b.hex_71.Def_SymQStabHull

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9)
open SymQStab.Structure (IsMonotone)
open SymQStab.Hull (fracPts pert)

theorem SymQStab.Hull.split :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ),
      IsBalanced f → IsBounded f → 1 < (SymQStab.Hull.fracPts f).card →
      ∃ (f₁ f₂ : (Fin N → Bool) → ℝ) (a b : ℝ),
        0 < a ∧ 0 < b ∧ a + b = 1 ∧
        (∀ z, f z = a * f₁ z + b * f₂ z) ∧
        IsBalanced f₁ ∧ IsBounded f₁ ∧
        IsBalanced f₂ ∧ IsBounded f₂ ∧
        (SymQStab.Hull.fracPts f₁).card < (SymQStab.Hull.fracPts f).card ∧
        (SymQStab.Hull.fracPts f₂).card < (SymQStab.Hull.fracPts f).card := by
  sorry
