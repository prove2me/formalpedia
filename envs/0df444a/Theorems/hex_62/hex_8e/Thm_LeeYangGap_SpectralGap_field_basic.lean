-- Prove2me | Theorems.hex_62.hex_8e.Thm_LeeYangGap_SpectralGap_field_basic
-- name    : LeeYangGap.SpectralGap.field_basic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:52.159211+00:00
-- url     : https://prove2.me/theorems/628e0883-5984-4f02-a9c8-6301f947edf3
-- title:
--   $H_h$ is Hermitian and $\|H_h\|\le\Gamma$
-- statement:
--   Let $H=\sum_{ij}H_{ij}$ be built from a finite list of bonds and $H_h=H-h\sum_iZ_i$. Then $H_h$ is Hermitian. If every bond satisfies the Lee–Yang condition, then $W=\sum_{ij}w^z_{ij}\ge0$, and for $h\ge0$
--   $$\|H_h\|\le\Gamma=3W+nh.$$
--
--   This is the operator-norm bound stated after Eq. (7) of the source.
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Section 2, Eq. (7) and the sentence following it

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

theorem field_basic {n : ℕ} (B : System n) (h : ℝ) :
    (fieldHamiltonian B h).IsHermitian ∧
    (IsLeeYang B → 0 ≤ weight B ∧ (0 ≤ h → ‖fieldHamiltonian B h‖ ≤ gamma B h)) := by sorry
end LeeYangGap.SpectralGap
