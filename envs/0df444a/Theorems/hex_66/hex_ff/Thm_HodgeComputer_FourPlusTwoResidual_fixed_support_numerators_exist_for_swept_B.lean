-- Prove2me | Theorems.hex_66.hex_ff.Thm_HodgeComputer_FourPlusTwoResidual_fixed_support_numerators_exist_for_swept_B
-- name    : HodgeComputer.FourPlusTwoResidual.fixed_support_numerators_exist_for_swept_B
-- status  : Open
-- author  : @pageman
-- created : 2026-11-28T09:07:58.064822+00:00
-- url     : https://prove2.me/theorems/66ff5468-c6ea-4efb-9729-d4289a753a18
-- title:
--   Macaulay/shivm numerators exist on a degree-$\ge 361$ swept support
-- statement:
--   **Claim.** If there exists a nonzero affine $B$ with $h\nmid B$ and $\deg B\ge 361$, then there exist a (possibly different) admissible support $B$, a pole order $n$, and numerators $N=(N_0,N_1,N_2)$ satisfying `FixedSupportEquation B n N`:
--   $$
--   2\,B\sum_i N_i\partial_i h - 3\,h\Bigl(B\sum_i\partial_i N_i - n\sum_i N_i\partial_i B\Bigr) = 3\,y^3 B^{n+1}.
--   $$
--
--   For fixed high-degree swept support the cleared identity is **linear** in the unknown numerators $N$ (dossier Lemma L9). The Hexagon math.AC / cs.SC donors (Macaulay resultant; syzygy/Koszul; shivm rank certificate) supply the expected nonconstructive solvability once $\deg B$ clears the projected-sweep threshold. Low-degree Macaulay ansätze (linear/quadratic $B$, structured $N=(0,f,0)$, gradient ansätze, $B=h+1$, and the denominator-free $n=0$ branch through degree $4$) are inconsistent over $\mathbb{Q}$ and over $\mathbb{F}_{32003}$.
--
--   **Formalization Note.** WORMHOLE child of `fixed_support_linear_system_solvable`; strengthens `fixed_support_numerators_of_affine_swept_support` by requiring the Discussion #120 degree floor on the input support locus.
-- source:
--   hodge.computer four-plus-two residual Lemma L9; Hexagon math.AC/cs.SC Macaulay/shivm donors; WORMHOLE child of fixed_support_linear_system_solvable

import Definitions.hex_c7.hex_8c.Def_HodgeComputerFourPlusTwoRationalCurrent

open MvPolynomial

set_option autoImplicit false
noncomputable section

theorem HodgeComputer.FourPlusTwoResidual.fixed_support_numerators_exist_for_swept_B
    (hB : ∃ (B : MvPolynomial (Fin 3) ℂ),
      B ≠ 0 ∧
        ¬(HodgeComputer.FourPlusTwoResidual.affineCore ∣ B) ∧
          361 ≤ totalDegree B) :
    ∃ (B : MvPolynomial (Fin 3) ℂ) (n : ℕ) (N : Fin 3 → MvPolynomial (Fin 3) ℂ),
      B ≠ 0 ∧
        ¬(HodgeComputer.FourPlusTwoResidual.affineCore ∣ B) ∧
          HodgeComputer.FourPlusTwoResidual.FixedSupportEquation B n N := by sorry
