-- Prove2me | Theorems.hex_c6.hex_9c.Thm_NSWUGHard_MS_bonami
-- name    : NSWUGHard.MS.bonami
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:55:04.934478+00:00
-- url     : https://prove2.me/theorems/c69ce0de-9165-5661-89cd-a11b9cda5505
-- title:
--   Bonami's lemma on $\{0,1,2\}^R$
-- statement:
--   Let $h=\sum_{j}g_j$ be a finite sum of functions on $\{0,1,2\}^R$ (uniform measure) where each $g_j$ depends only on a set $S_j$ of at most $D$ coordinates. Then
--   $$\mathbb E[h^4]\le 16^D\,\big(\mathbb E[h^2]\big)^2.$$
--
--   This $(2,4)$-hypercontractive estimate for low-degree functions on a product of three-point spaces is the hypercontractivity input of the invariance principle behind Theorem 2.6.
-- source:
--   O'Donnell, Analysis of Boolean Functions, Sec. 9.3 and 10.3 (Bonami lemma for general product spaces); used for arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), Theorem 2.6, p. 9

import Mathlib
import Definitions.hex_b9.hex_e8.Def_NSWUGHard_MS

noncomputable section
open Classical

namespace NSWUGHard.MS

/-- Bonami's lemma on `{0,1,2}^R`: a sum of juntas on at most `D` coordinates each satisfies
`E[h^4] ≤ 16^D (E[h^2])^2`. -/
theorem bonami {R : ℕ} (D : ℕ) {ι : Type} [Fintype ι] (S : ι → Finset (Fin R))
    (g : ι → Cube 2 R → ℝ) (hg : ∀ j, IsJunta (S j) (g j)) (hS : ∀ j, (S j).card ≤ D) :
    cubeExp (q := 2) (fun y => (∑ j, g j y) ^ 4) ≤
      16 ^ D * cubeExp (q := 2) (fun y => (∑ j, g j y) ^ 2) ^ 2 := by sorry

end NSWUGHard.MS
