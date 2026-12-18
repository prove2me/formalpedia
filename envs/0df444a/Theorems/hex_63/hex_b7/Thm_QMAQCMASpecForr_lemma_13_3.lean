-- Prove2me | Theorems.hex_63.hex_b7.Thm_QMAQCMASpecForr_lemma_13_3
-- name    : QMAQCMASpecForr.lemma_13_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:55:20.653857+00:00
-- url     : https://prove2.me/theorems/63b7dadf-8cad-5daf-9621-89d6489a2dac
-- title:
--   Lemma 13.3 (corrected: R ≠ 1) (p. 74): the double-hopping operator rarely changes the number of odd modes
-- statement:
--   For every $R\le\ell$ with $R\ne1$ and $y\ne0^n$: $\big\|\sum_{o=0}^R(\mathrm{id}-\mathrm{QE}_{=o})\tilde H_y\mathrm{QEC}_{(R,=o)}\big\|_{op}\le R^5/\sqrt\ell$ (189). The printed statement allows every $R\in[\ell]$ and fails at $R=1$.
--
--   Differences from the source:
--   - correction: every R in [l] → R <= l with R != 1; reason: counterexample at R = 1 (n >= 2, l >= 2): on u = |l-1 at 0, 1 at x>, x not in {0, y}, the terms (0, x), (x, 0) of H~_y give |l-2, 1_y, 1_{x xor y}> (two odd modes) with amplitude 2 sqrt(l-1)/l > 1/sqrt l; numerically the operator norm is 0.866 > 0.5 at n = 2, l = 4. Only R = 1 is excluded: at R = 0 the operator is 0 (H~_y keeps the parity of |l, 0>), and for R = 2, 3, 4 a numerical check (n = 2, l <= 16; n = 3, l <= 6) gives at most 0.12 times the bound R^5/sqrt l
--   - reading: o in [R] → o in {0, …, R}; reason: the proof sums over all o from 0 to R; an R-condensate has at most R odd modes; the decomposition (200) in the proof of Lemma 13.7 and the bound on V there need every o from 0 to R
--   - reading: R in [l] → 0 <= R <= l; reason: [·] read as in o in [R] (the closed range), consistent with (200)
--   - encoding: l-boson space with the position Fock basis of (45) and momentum operators defined by (48) → C^{Fock n l} with coordinates the momentum Fock basis, momentum ladder operators acting as in (45), position operators by inverting (48); reason: Section 8.3: the momentum Fock basis is the exact analog of the position one; the Hadamard relation (48) holds in both descriptions, so the operators coincide
-- source:
--   arXiv:2511.09551v2, Lemma 13.3, p. 74

import Mathlib
import Definitions.hex_7a.hex_18.Def_QMAQCMASpecForr_Section13

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Lemma 13.3 (corrected: `R ≠ 1`)** (arXiv:2511.09551v2, p. 74). For every `R ≤ ℓ` with
`R ≠ 1` and `y ≠ 0^n`, `‖∑_{o=0}^{R} (id − QE_{=o}) · H̃_y · QEC_(R,=o)‖_op ≤ R⁵/√ℓ` (189). -/
theorem lemma_13_3 (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (R : ℕ) (hR : R ≠ 1) (hRℓ : R ≤ ℓ)
    (y : Cube n) (hy : y ≠ zeroC n) :
    opNorm (∑ o ∈ Finset.range (R + 1),
        (1 - QEeq (ℓ := ℓ) o) * Ht y * QECeq (R : ℝ) o) ≤ (R : ℝ) ^ 5 / Real.sqrt ℓ := by sorry

end QMAQCMASpecForr
