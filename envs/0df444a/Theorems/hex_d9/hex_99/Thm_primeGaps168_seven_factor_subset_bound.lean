-- Prove2me | Theorems.hex_d9.hex_99.Thm_primeGaps168_seven_factor_subset_bound
-- name    : primeGaps168_seven_factor_subset_bound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T13:33:13.98041+00:00
-- url     : https://prove2.me/theorems/d999845d-ad42-5c0d-b6e8-30185e48f6b5
-- title:
--   A subset sum estimate for the seven-factor integral in row 11 of PrimeGaps168
-- statement:
--   Let $f:\mathbb R^6\to\mathbb R$. Whenever $f(x)\ne 0$, assume the six coordinates and $1-\sum_i x_i$ are all at least $0.14268$. At each such point suppose there are real weights $g(D)$ on the subsets of a seven-element set. The weights may depend on $x$. Require
--   $$g(D)\in\begin{cases}
--   [0,1] & |D|=0,2,\\
--   [-1,0] & |D|=1,3,\\
--   [-3.204,0] & |D|=4,\\
--   \{0\} & |D|\ge 5
--   \end{cases}$$
--   and suppose
--   $$|f(x)|\le \frac{(84.91+\sum_D g(D))^2}{(0.14268)^7}.$$
--   Then $|\int f|/7!\le 10^{-14}$ for the Lebesgue integral, using Lean's convention of zero for nonintegrable functions.
--
--   This criterion uses the subset weights and three-colour contribution of entry $(k,j)=(11,5)$. Checking its hypotheses for the original sieve integrand is a separate step.
-- source:
--   Derived lemma for Xinrui Li, PrimeGaps168, https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/certificates/cells.tsv (row k=11, j=5, N=7), https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/src/Target168GateAuditLabelsPnt.lean#L19-L54 (subset charges and support), https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/src/Target168PreN.lean#L22-L24 (HighIntegrals).

import Mathlib
open MeasureTheory Finset

theorem primeGaps168_seven_factor_subset_bound (f : (Fin 6 → ℝ) → ℝ)
    (hs : ∀ x, f x ≠ 0 → (∀ i, 0.14268 ≤ x i) ∧
      0.14268 ≤ 1 - ∑ i, x i ∧
      ∃ g : Finset (Fin 7) → ℝ,
        (∀ D, (if D.card = 1 ∨ D.card = 3 then -1 else if D.card = 4 then -3.204 else 0) ≤ g D ∧
          g D ≤ (if D.card = 0 ∨ D.card = 2 then 1 else 0)) ∧
        |f x| ≤ ((∑ D ∈ univ.powerset, g D) + 84.91)^2 / 0.14268^7) :
    |∫ x, f x| / (Nat.factorial 7 : ℝ) ≤ 1 / 10^14  := by sorry
