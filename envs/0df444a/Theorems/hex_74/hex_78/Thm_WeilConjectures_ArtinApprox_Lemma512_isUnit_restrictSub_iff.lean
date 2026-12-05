-- Prove2me | Theorems.hex_74.hex_78.Thm_WeilConjectures_ArtinApprox_Lemma512_isUnit_restrictSub_iff
-- name    : WeilConjectures.ArtinApprox.Lemma512.isUnit_restrictSub_iff
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:27.689711+00:00
-- url     : https://prove2.me/theorems/7478ae34-6a1f-5ac7-87f9-4d4c03058a83
-- title:
--   Units of the restricted subalgebra
-- statement:
--   Let $R\subseteq K[[x_0,\dots,x_n]]$ be a henselian local $K$-subalgebra containing the $x_i$ whose maximal ideal consists of the series with zero constant term. An element of `restrictSub R` is a unit iff its constant term is nonzero.
-- source:
--   G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Lemma 2.5, p. 17. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_84.hex_50.Def_WeilConjectures_ArtinApprox_Lemma512Restrict

open WeilConjectures WeilConjectures.ArtinApprox
open WeilConjectures.ArtinApprox.Lemma512
open MvPowerSeries IsLocalRing
open WeilConjectures.ArtinApprox.Formal
universe u
variable {K : Type u} [Field K] {n : ℕ}
variable {R : Subalgebra K (MvPowerSeries (Fin (n + 1)) K)} [hR : HenselianLocalRing R]

theorem WeilConjectures.ArtinApprox.Lemma512.isUnit_restrictSub_iff
    (hmax : ∀ x : R, x ∈ @maximalIdeal R _ hR.toIsLocalRing ↔
      constantCoeff (x : MvPowerSeries (Fin (n + 1)) K) = 0)
    (a : restrictSub R) : IsUnit a ↔ constantCoeff (a : MvPowerSeries (Fin n) K) ≠ 0 := by sorry
