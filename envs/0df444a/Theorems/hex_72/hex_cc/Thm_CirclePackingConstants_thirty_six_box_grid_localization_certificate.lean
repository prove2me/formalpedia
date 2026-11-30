-- Prove2me | Theorems.hex_72.hex_cc.Thm_CirclePackingConstants_thirty_six_box_grid_localization_certificate
-- name    : CirclePackingConstants.thirty_six_box_grid_localization_certificate
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T10:36:48.44418+00:00
-- url     : https://prove2.me/theorems/72cc6f58-4399-4e21-a64d-d038e84a3afd
-- title:
--   An integer-box localization certificate for 36-point square packing
-- statement:
--   There is a positive integer $m$ with the following finite localization property. Label 36 boxes by pairs $(u_i,v_i)$ of integer coordinates in $\{0,\ldots,60m\}^2$. Require a label on each of the sides $u=0$ and $v=0$, and a label on at least one of the sides $u=60m$ and $v=60m$.
--
--   Suppose every pair of distinctly indexed labels satisfies
--   $$
--   (|u_i-u_j|+1)^2+(|v_i-v_j|+1)^2>(12m)^2.
--   $$
--   Then the 36 vertices of the regular grid $(12ma,12mb)$, for $0\le a,b\le5$, can be matched injectively to the labels so that the absolute error in each coordinate is strictly less than $m$.
--
--   This is a certificate target for the global search. The pairwise test is the integer upper bound on squared distances between points in unit boxes. The conclusion confines any surviving boxes to neighborhoods of the regular grid.
-- source:
--   Original finite-mesh reduction for the Prove2Me three-side 36-point close-pair theorem (b0cea23b-ace5-40ad-8d18-8e3da631c47e). The grid configuration is in Graham and Lubachevsky, Repeated Patterns of Dense Packings of Equal Disks in a Square, Fig. 2.4 and §3, https://doi.org/10.37236/1240. For interval branch-and-bound methodology, see Markót (2021), §§3–4, https://doi.org/10.1007/s10898-021-01086-z.

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants

namespace CirclePackingConstants

theorem thirty_six_box_grid_localization_certificate :
    ∃ m : ℕ, 0 < m ∧
      ∀ q : Fin 36 → Fin (60 * m + 1) × Fin (60 * m + 1),
        (∃ i, (q i).1.val = 0) →
        (∃ i, (q i).2.val = 0) →
        ((∃ i, (q i).1.val = 60 * m) ∨ (∃ i, (q i).2.val = 60 * m)) →
        (∀ i j, i ≠ j →
          (12 * (m : ℤ)) ^ 2 <
            (|(q i).1.val - ((q j).1.val : ℤ)| + 1) ^ 2 +
            (|(q i).2.val - ((q j).2.val : ℤ)| + 1) ^ 2) →
        ∃ f : Fin 6 × Fin 6 ↪ Fin 36, ∀ a b : Fin 6,
          |(q (f (a, b))).1.val - 12 * (m : ℤ) * a.val| < (m : ℤ) ∧
          |(q (f (a, b))).2.val - 12 * (m : ℤ) * b.val| < (m : ℤ) := by sorry

end CirclePackingConstants
