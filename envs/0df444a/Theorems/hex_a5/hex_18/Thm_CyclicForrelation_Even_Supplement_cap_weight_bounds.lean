-- Prove2me | Theorems.hex_a5.hex_18.Thm_CyclicForrelation_Even_Supplement_cap_weight_bounds
-- name    : CyclicForrelation.Even.Supplement.cap_weight_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:36:49.842719+00:00
-- url     : https://prove2.me/theorems/a518156b-69a7-560d-83c3-9227a3441f7a
-- title:
--   Eq. (23): $|w_y|\le1$ and $N^{-1}\sum_y w_y=c_n$
-- statement:
--   Let $G=\mathbb F_2^n$, $N=2^n$, $H$ the normalized Hadamard matrix, $Q(x)=(-1)^{\sum_{i<j}x_ix_j}$, and $\chi_\eta$ the character with $\eta=1^n$ if $n\equiv1\pmod 4$ and $\eta=0$ otherwise. Let $w_y=(D_QHD_{Q\chi_\eta}HD_QH)_{yy}$ and $c_n=\frac1N\operatorname{Tr}(D_QHD_QHD_{Q\chi_\eta}H)$. Then
--   $$|w_y|\le1\quad\text{for all }y,\qquad \frac1N\sum_{y}w_y=c_n.$$
--
--   The first bound holds because the matrix is orthogonal; the second is cyclicity of the trace.
-- source:
--   Yuxin Zhang and Changpeng Shao, Exponential quantum-classical query separations for cyclic Forrelation, STOC 2027 submission #333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf, p. 15, Eq. (23).

import Definitions.hex_ab.hex_90.Def_CyclicForrelation_Even_Supplement_quadraticCap

namespace CyclicForrelation.Even.Supplement

/-- Eq. (23): the diagonal weights satisfy |w_y| ≤ 1 and N⁻¹ Σ_y w_y = c_n. -/
theorem cap_weight_bounds (n : ℕ) :
    (∀ y : Cube n, |capWeight n y| ≤ 1) ∧
      ∑ y, capWeight n y = (cubeSize n : ℝ) * capConstant n := by sorry

end CyclicForrelation.Even.Supplement
