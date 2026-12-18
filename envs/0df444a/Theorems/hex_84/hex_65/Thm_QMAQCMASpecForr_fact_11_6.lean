-- Prove2me | Theorems.hex_84.hex_65.Thm_QMAQCMASpecForr_fact_11_6
-- name    : QMAQCMASpecForr.fact_11_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:47:01.632754+00:00
-- url     : https://prove2.me/theorems/84655463-aeb6-53c3-bc61-cf876ef654a2
-- title:
--   Fact 11.6 (p. 57): norms of hopping operators on r-condensates
-- statement:
--   For $y\ne0$ and all $r\ge0$: $\|\tilde G_y\mathrm{Con}_r\|_{op}\le\sqrt r+\sqrt{2+4r}$ (108a) and $\|\tilde H_y\mathrm{Con}_r\|_{op}\le9r+9$ (108b).
--
--   Differences from the source:
--   - encoding: for all r >= 0 → r a natural number; reason: Con_r = Con_floor(r) and the bounds are increasing in r, so the real case follows
--   - encoding: l-boson space with the position Fock basis of (45) and momentum operators defined by (48) → C^{Fock n l} with coordinates the momentum Fock basis, momentum ladder operators acting as in (45), position operators by inverting (48); reason: Section 8.3: the momentum Fock basis is the exact analog of the position one; the Hadamard relation (48) holds in both descriptions, so the operators coincide
-- source:
--   arXiv:2511.09551v2, Fact 11.6, p. 57

import Mathlib
import Definitions.hex_ba.hex_53.Def_QMAQCMASpecForr_Purify

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Fact 11.6 (Norm of hopping operators for condensates)** (arXiv:2511.09551v2, p. 57). For
`y ≠ 0` and all `r ≥ 0`, `‖G̃_y · Con_r‖_op ≤ √r + √(2 + 4r)` (108a) and
`‖H̃_y · Con_r‖_op ≤ 9r + 9` (108b). -/
theorem fact_11_6 (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (y : Cube n) (hy : y ≠ zeroC n)
    (r : ℕ) :
    opNorm (Gt (ℓ := ℓ) y * Con (r : ℝ)) ≤ Real.sqrt r + Real.sqrt (2 + 4 * r) ∧
      opNorm (Ht (ℓ := ℓ) y * Con (r : ℝ)) ≤ 9 * r + 9 := by sorry

end QMAQCMASpecForr
