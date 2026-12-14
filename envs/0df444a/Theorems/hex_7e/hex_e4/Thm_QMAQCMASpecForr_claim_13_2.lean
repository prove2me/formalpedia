-- Prove2me | Theorems.hex_7e.hex_e4.Thm_QMAQCMASpecForr_claim_13_2
-- name    : QMAQCMASpecForr.claim_13_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:54:15.771873+00:00
-- url     : https://prove2.me/theorems/7ee4c206-ad8e-5197-9af9-273239ba0351
-- title:
--   Claim 13.2 (p. 74): |diff²_y(u)| ≤ (R+1)²
-- statement:
--   For every $(R,o)$-quasi-even condensate $u$ and every $y\in\{0,1\}^n$ with $y\ne0^n$: $|\mathrm{diff}^2_y(u)|\le(R+1)^2$ (188).
--
--   Differences from the source:
--   - encoding: |diff^2_y(u)| → Set.ncard of the (finite) set diff^2_y(u); reason: the set is finite
--   - encoding: l-boson space with the position Fock basis of (45) and momentum operators defined by (48) → C^{Fock n l} with coordinates the momentum Fock basis, momentum ladder operators acting as in (45), position operators by inverting (48); reason: Section 8.3: the momentum Fock basis is the exact analog of the position one; the Hadamard relation (48) holds in both descriptions, so the operators coincide
-- source:
--   arXiv:2511.09551v2, Claim 13.2, p. 74

import Mathlib
import Definitions.hex_7a.hex_18.Def_QMAQCMASpecForr_Section13

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Claim 13.2** (arXiv:2511.09551v2, p. 74). For every `(R, o)`-quasi-even condensate `u` and
every `y ∈ {0,1}^n` with `y ≠ 0^n`, `|diff²_y(u)| ≤ (R+1)²` (188). -/
theorem claim_13_2 (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (R : ℕ) (o : ℝ) (u : Fock n ℓ)
    (hu : IsQEC R o u) (y : Cube n) (hy : y ≠ zeroC n) :
    ((diff2 y (fun x => occ u x)).ncard : ℝ) ≤ ((R : ℝ) + 1) ^ 2 := by sorry

end QMAQCMASpecForr
