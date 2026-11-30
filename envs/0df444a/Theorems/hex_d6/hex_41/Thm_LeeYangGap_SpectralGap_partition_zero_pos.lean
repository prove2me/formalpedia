-- Prove2me | Theorems.hex_d6.hex_41.Thm_LeeYangGap_SpectralGap_partition_zero_pos
-- name    : LeeYangGap.SpectralGap.partition_zero_pos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:51.642353+00:00
-- url     : https://prove2.me/theorems/d6410388-2005-4b11-9a7a-a1bf6bc91124
-- title:
--   $Z_\epsilon(0)$ is a positive real number
-- statement:
--   For any system, inverse temperature and number of layers $M$, the Trotterized partition function at the origin is a positive real number:
--   $$Z_\epsilon(0)=\langle0|L^\dagger L|0\rangle^M=\|L|0\rangle\|^{2M}>0,$$
--   because every layer projects onto the all-zero configuration and $L$ is invertible.
--
--   This normalizes the real centre value of $\log Z_\epsilon$ (Lemma 3, Eq. (55)).
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Appendix A, proof of Lemma 3, Eq. (55)

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

theorem partition_zero_pos {n : ℕ} (B : System n) (β : ℝ) (M : ℕ) :
    0 < (trotterPartition B β M 0).re ∧ (trotterPartition B β M 0).im = 0 := by sorry
end LeeYangGap.SpectralGap
