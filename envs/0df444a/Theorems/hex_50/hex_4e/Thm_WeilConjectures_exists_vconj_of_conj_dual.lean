-- Prove2me | Theorems.hex_50.hex_4e.Thm_WeilConjectures_exists_vconj_of_conj_dual
-- name    : WeilConjectures.exists_vconj_of_conj_dual
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T10:04:14.360552+00:00
-- url     : https://prove2.me/theorems/504ef72a-40af-40fb-bbb3-ea79614013e2
-- title:
--   V-Conjugation from Dual-Frobenius Intertwiner
-- statement:
--   Given $e_{\mathrm{mid}}.\mathrm{conj}(F)=(q F^{-1})^*$, produce $g_{\mathrm{mid}}.\mathrm{conj}(F)=q F^{-1}$ (inverse of the dualEquiv bridge).
-- source:
--   LinearEquiv.conj; similar-to-transpose spine; MSC 15A21

import Mathlib

/-- LA wormhole (MSC 15A21 / invert `exists_dualEquiv_of_conj_eq_smul_symm`):
from a dual-Frobenius intertwiner `eMid.conj F = (q • F⁻¹).dualMap` produce a
$V$-conjugation `gMid.conj F = q • F⁻¹`.

Routes through the similar-to-transpose / dual-transpose spine already opened under
`exists_dualEquiv_of_conj_eq_smul_symm` (`9785dce4`). -/

theorem WeilConjectures.exists_vconj_of_conj_dual
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (F : V ≃ₗ[K] V) (q : K)
    (eMid : V ≃ₗ[K] Module.Dual K V)
    (he : eMid.conj (F : V →ₗ[K] V) = (q • (F.symm : V →ₗ[K] V)).dualMap) :
    ∃ (gMid : V ≃ₗ[K] V),
      gMid.conj (F : V →ₗ[K] V) = q • (F.symm : V →ₗ[K] V) := by
  sorry
