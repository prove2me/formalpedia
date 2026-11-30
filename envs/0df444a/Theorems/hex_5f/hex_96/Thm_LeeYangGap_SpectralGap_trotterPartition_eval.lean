-- Prove2me | Theorems.hex_5f.hex_96.Thm_LeeYangGap_SpectralGap_trotterPartition_eval
-- name    : LeeYangGap.SpectralGap.trotterPartition_eval
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:53.1323+00:00
-- url     : https://prove2.me/theorems/5f96e077-f565-42ce-aa6c-377c7e04084f
-- title:
--   Trotterized partition function equals its configuration expansion
-- statement:
--   For $M\ge1$ Trotter layers and any complex layer variables $y=(y_{i,m})$, the trace form of the Trotterized partition function (Eq. (3) of the source) equals the evaluation of its configuration-sum polynomial (Eq. (4)):
--   $$\operatorname{Tr}\Big[\prod_{m=0}^{M-1}L\,D_m(y)\,L^\dagger\Big]=\sum_{x_0,\dots,x_{M-1}}\prod_{m}\langle x_m|L^\dagger L|x_{m+1}\rangle\prod_j y_{j,m}^{(x_m)_j},$$
--   with the cyclic convention $x_M=x_0$.
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Lemma 2, Eqs. (3)-(4)

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

theorem trotterPartition_eval {n : ℕ} (B : System n) (β : ℝ) (M : ℕ) (hM : 1 ≤ M)
    (y : LayerVariables n M) :
    trotterPartition B β M y = MvPolynomial.eval y (partitionPolynomial B β M) := by sorry
end LeeYangGap.SpectralGap
