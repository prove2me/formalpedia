-- Prove2me | Theorems.hex_58.hex_b7.Thm_LeeYangGap_SpectralGap_mexp_smul_hermitian
-- name    : LeeYangGap.SpectralGap.mexp_smul_hermitian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:54.115521+00:00
-- url     : https://prove2.me/theorems/58b7a0ee-88d5-42fa-a435-9152dcba3a0a
-- title:
--   Spectral formula for exponentials of Hermitian matrices
-- statement:
--   Let $H=U\,\mathrm{diag}(E_l)\,U^\dagger$ be the spectral decomposition of a Hermitian matrix. Then for every complex $c$,
--   $$e^{cH}=U\,\mathrm{diag}\big(e^{cE_l}\big)\,U^\dagger .$$
--
--   This is the eigenbasis expansion of $e^{-\beta H_h}$ and $e^{\pm tH_h}$ used in Lemma 12 (Eq. (44)) and Theorem 11 of the source.
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Lemma 12, Eq. (44)

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

theorem mexp_smul_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Operator ι)
    (hH : H.IsHermitian) (c : ℂ) :
    mexp (c • H) = (hH.eigenvectorUnitary : Operator ι) *
      Matrix.diagonal (fun l => Complex.exp (c * hH.eigenvalues l)) *
      star (hH.eigenvectorUnitary : Operator ι) := by sorry
end LeeYangGap.SpectralGap
