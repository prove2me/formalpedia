-- Prove2me | Theorems.hex_a9.hex_66.Thm_QMAQCMASpecForr_corollary_13_11
-- name    : QMAQCMASpecForr.corollary_13_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:55:54.78817+00:00
-- url     : https://prove2.me/theorems/a96668c1-3d69-5acf-9903-b18cf6ef5c23
-- title:
--   Corollary 13.11 (p. 83): a single controlled sandwiched query preserves quasi-evenness
-- statement:
--   For all $o$, $R\le\ell^{1/10}/2$, $1\le d\le R$ and unitaries $A$ on the register $A$: $\big\|\mathrm{QE}_{\ge o+d}\big(\sum_{y,b}A|b,y\rangle\langle b,y|\otimes(\tilde X_{U_y}\otimes e_1(\mathrm{Con}_R\tilde G^2_y\mathrm{Con}_R)+\tilde Z_{U_y}\otimes e_0(\mathrm{Con}_R\tilde G^2_y\mathrm{Con}_R))^b\big)\mathrm{QE}_o\big\|_{op}\le\big(\frac{2^{14}R^5d}{\sqrt\ell}\big)^{d/4}$ (220), $\mathrm{id}_A$ omitted on the projectors.
--
--   Differences from the source:
--   - encoding: the register A with |b,y><b,y| → {0,1} x {0,1}^n x W; reason: the register of Part IV
--   - encoding: functions of a Hermitian operator (diagonalize and apply f) → continuous functional calculus (cfc) / matrix exponential; reason: the same operator for Hermitian matrices
--   - encoding: l-boson space with the position Fock basis of (45) and momentum operators defined by (48) → C^{Fock n l} with coordinates the momentum Fock basis, momentum ladder operators acting as in (45), position operators by inverting (48); reason: Section 8.3: the momentum Fock basis is the exact analog of the position one; the Hadamard relation (48) holds in both descriptions, so the operators coincide
-- source:
--   arXiv:2511.09551v2, Corollary 13.11, p. 83

import Mathlib
import Definitions.hex_7a.hex_18.Def_QMAQCMASpecForr_Section13

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Corollary 13.11 (Single controlled query preserves quasi-evenness)** (arXiv:2511.09551v2,
p. 83). For all `o`, `R ≤ ℓ^{1/10}/2`, `1 ≤ d ≤ R` and unitaries `A` on the register `A`,
`‖QE_{≥o+d}(∑_{y,b} A·|b, y⟩⟨b, y| ⊗ (X̃_{U_y} ⊗ e₁(…) + Z̃_{U_y} ⊗ e₀(…))^b) QE_o‖_op ≤
(2^{14}R⁵d/√ℓ)^{d/4}` (220). -/
theorem corollary_13_11 (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (W : Type) [Fintype W]
    [DecidableEq W] (A : Matrix (Reg n W) (Reg n W) ℂ) (hA : A ∈ Matrix.unitaryGroup (Reg n W) ℂ)
    (o R d : ℕ) (hR : (R : ℝ) ≤ (ℓ : ℝ) ^ ((1 : ℝ) / 10) / 2) (hd1 : 1 ≤ d) (hdR : d ≤ R) :
    opNorm (onUS (QEge (ℓ := ℓ) (o + d)) * query1311 A (R : ℝ) * onUS (QE (o : ℝ))) ≤
      ((2 : ℝ) ^ 14 * (R : ℝ) ^ 5 * d / Real.sqrt ℓ) ^ ((d : ℝ) / 4) := by sorry

end QMAQCMASpecForr
