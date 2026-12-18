-- Prove2me | Theorems.hex_6f.hex_e1.Thm_QMAQCMASpecForr_corollary_13_4
-- name    : QMAQCMASpecForr.corollary_13_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:55:04.357681+00:00
-- url     : https://prove2.me/theorems/6fe1c945-bd24-55d4-91d2-e60bef93173c
-- title:
--   Corollary 13.4 (corrected: R ≠ 1) (p. 76): the same bound for G̃²_y
-- statement:
--   For every $R\le\ell$ with $R\ne1$ and $y\ne0^n$: $\big\|\sum_{o=0}^R(\mathrm{id}-\mathrm{QE}_{=o})\tilde G^2_y\mathrm{QEC}_{(R,=o)}\big\|_{op}\le R^5/\sqrt\ell$ (195).
--
--   Differences from the source:
--   - correction: every R in [l] → R <= l with R != 1; reason: G~^2_y = H~_y + id on l bosons and (id - QE_=o) QEC_(R,=o) = 0, so the operator equals that of Lemma 13.3, which fails at R = 1 (norm 0.866 > 0.5 at n = 2, l = 4). Excluded case: R = 1 only (as in Lemma 13.3)
--   - reading: o in [R] → o in {0, …, R}; reason: as in Lemma 13.3
--   - reading: R in [l] → 0 <= R <= l; reason: as in Lemma 13.3
--   - encoding: l-boson space with the position Fock basis of (45) and momentum operators defined by (48) → C^{Fock n l} with coordinates the momentum Fock basis, momentum ladder operators acting as in (45), position operators by inverting (48); reason: Section 8.3: the momentum Fock basis is the exact analog of the position one; the Hadamard relation (48) holds in both descriptions, so the operators coincide
-- source:
--   arXiv:2511.09551v2, Corollary 13.4, p. 76

import Mathlib
import Definitions.hex_7a.hex_18.Def_QMAQCMASpecForr_Section13

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Corollary 13.4 (corrected: `R ≠ 1`)** (arXiv:2511.09551v2, p. 76). For every `R ≤ ℓ` with
`R ≠ 1` and `y ≠ 0^n`, `‖∑_{o=0}^{R} (id − QE_{=o}) · G̃²_y · QEC_(R,=o)‖_op ≤ R⁵/√ℓ` (195). -/
theorem corollary_13_4 (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (R : ℕ) (hR : R ≠ 1)
    (hRℓ : R ≤ ℓ) (y : Cube n) (hy : y ≠ zeroC n) :
    opNorm (∑ o ∈ Finset.range (R + 1),
        (1 - QEeq (ℓ := ℓ) o) * Gt2 y * QECeq (R : ℝ) o) ≤ (R : ℝ) ^ 5 / Real.sqrt ℓ := by sorry

end QMAQCMASpecForr
