-- Prove2me | Theorems.hex_7e.hex_b0.Thm_LeeYangGap_SpectralGap_layer_gram_LY
-- name    : LeeYangGap.SpectralGap.layer_gram_LY
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:11:15.480776+00:00
-- url     : https://prove2.me/theorems/7eb01164-76ba-4b59-8cd9-22322dc3688b
-- title:
--   $L^\dagger L$ is a Lee–Yang operator
-- statement:
--   Let $H=\sum_{ij}H_{ij}$ be a Lee–Yang Hamiltonian, $\epsilon\ge0$, and $L=\prod_{ij}e^{-\frac\epsilon2H_{ij}}$ the product of bond exponentials of Eq. (5) of the source. Then the generating polynomial of $L^\dagger L$,
--   $$\sum_{x,x'}(L^\dagger L)_{xx'}\,z^xw^{x'},$$
--   has no zero when all $|z_i|<1$ and $|w_i|<1$.
--
--   $L^\dagger L$ is the transfer operator between consecutive Trotter layers in Eq. (4); this is the operator-level statement of the Suzuki–Fisher zero-freeness used in Lemma 2.
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Lemma 2 and Eqs. (4)-(5) (cited Suzuki-Fisher theorem [48])

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

theorem layer_gram_LY {n : ℕ} (B : System n) (hLY : IsLeeYang B) (ε : ℝ) (hε : 0 ≤ ε) :
    IsLY ((layerL B ε)ᴴ * layerL B ε) := by sorry
end LeeYangGap.SpectralGap
