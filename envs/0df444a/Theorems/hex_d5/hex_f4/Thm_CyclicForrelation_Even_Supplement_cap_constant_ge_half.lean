-- Prove2me | Theorems.hex_d5.hex_f4.Thm_CyclicForrelation_Even_Supplement_cap_constant_ge_half
-- name    : CyclicForrelation.Even.Supplement.cap_constant_ge_half
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:36:49.849338+00:00
-- url     : https://prove2.me/theorems/d5f4505f-ccbe-5d79-860a-470e5b6dc9da
-- title:
--   $|c_n|\ge 1/2$ for all $n$
-- statement:
--   Let $G=\mathbb F_2^n$, $N=2^n$, $H$ the normalized Hadamard matrix, $Q(x)=(-1)^{\sum_{i<j}x_ix_j}$, and $\chi_\eta$ the character with $\eta=1^n$ if $n\equiv1\pmod 4$ and $\eta=0$ otherwise. Let $c_n=\frac1N\operatorname{Tr}(D_QH D_QH D_{Q\chi_\eta}H)$. Then for every $n\ge0$,
--   $$|c_n|\ge\frac12 .$$
--
--   This is the form of Lemma 7 used in the proof of Theorem 8: since $\varepsilon<1/2\le|c_n|$, an $\varepsilon$-estimate of $T_{2m+1}=\sigma c_n$ determines $\sigma$. (For $n=0$ one has $c_0=1$.)
-- source:
--   Yuxin Zhang and Changpeng Shao, Exponential quantum-classical query separations for cyclic Forrelation, STOC 2027 submission #333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf, p. 13, Lemma 7, and p. 16 (use of $|c_n|\ge1/2$ in Theorem 8).

import Definitions.hex_ab.hex_90.Def_CyclicForrelation_Even_Supplement_quadraticCap

namespace CyclicForrelation.Even.Supplement

/-- Consequence of Lemma 7 used in Theorem 8 (including the degenerate case n = 0, where c_0 = 1):
|c_n| ≥ 1/2 for every n. -/
theorem cap_constant_ge_half (n : ℕ) : 1 / 2 ≤ |capConstant n| := by sorry

end CyclicForrelation.Even.Supplement
