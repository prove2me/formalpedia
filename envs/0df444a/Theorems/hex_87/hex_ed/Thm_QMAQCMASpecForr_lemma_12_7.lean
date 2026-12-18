-- Prove2me | Theorems.hex_87.hex_ed.Thm_QMAQCMASpecForr_lemma_12_7
-- name    : QMAQCMASpecForr.lemma_12_7
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T10:50:15.524657+00:00
-- url     : https://prove2.me/theorems/87eda2fd-97e3-52ca-8a7a-829ead9fb7d1
-- title:
--   Lemma 12.7 (p. 62): truncated Taylor approximation of exp(−W/s) on condensates
-- statement:
--   Let $W$ be an operator on the $\ell$-boson space with a constant $M>0$ such that for all integers $m>0$, $\|\mathrm{Con}_mW\mathrm{Con}_m\|_{op}\le Mm$ (125a) and $W\mathrm{Con}_m=\mathrm{Con}_{m+2}W\mathrm{Con}_m=\mathrm{Con}_{m+2}W\mathrm{Con}_{m+2}\mathrm{Con}_m$ (125b). Then for all $r\ge0$, $s\ge3M$, $1/e\ge\varepsilon>0$ and $d\ge4\ln(1/\varepsilon)+r$: $\|(\mathrm{Taylor}_d(-W/s)-\exp(-W/s))\mathrm{Con}_r\|_{op}\le\varepsilon$ (126).
--
--   Differences from the source:
--   - encoding: an operator W; r >= 0, d → a matrix on the l-boson space; r, d natural numbers (Con_r and the Taylor degree are integer-indexed); reason: the operators of the paper act on the l-boson space (p. 41)
--   - encoding: functions of a Hermitian operator (diagonalize and apply f) → continuous functional calculus (cfc) / matrix exponential; reason: the same operator for Hermitian matrices
-- source:
--   arXiv:2511.09551v2, Lemma 12.7, p. 62

import Mathlib
import Definitions.hex_fe.hex_c5.Def_QMAQCMASpecForr_Poly

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Lemma 12.7 (Truncated Taylor condensate approximation)** (arXiv:2511.09551v2, p. 62). If `W`
satisfies (125a)–(125b) with a constant `M > 0`, then for all `r ≥ 0`, `s ≥ 3M`, `1/e ≥ ε > 0`
and `d ≥ 4 ln(1/ε) + r`, `‖(Taylor_d(−W/s) − exp(−W/s)) · Con_r‖_op ≤ ε` (126). -/
theorem lemma_12_7 (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (W : Matrix (Fock n ℓ) (Fock n ℓ) ℂ)
    (M : ℝ) (hM : 0 < M) (hW : Pred127 M W) (r : ℕ) (s : ℝ) (hs : 3 * M ≤ s) (ε : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ Real.exp (-1)) (d : ℕ) (hd : 4 * Real.log (1 / ε) + r ≤ d) :
    opNorm ((polyOp (taylorPoly d) (-(1 / s) • W) - NormedSpace.exp (-(1 / s) • W)) *
      Con (r : ℝ)) ≤ ε := by sorry

end QMAQCMASpecForr
