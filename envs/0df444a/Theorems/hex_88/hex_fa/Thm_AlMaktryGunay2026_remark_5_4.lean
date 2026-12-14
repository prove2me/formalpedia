-- Prove2me | Theorems.hex_88.hex_fa.Thm_AlMaktryGunay2026_remark_5_4
-- name    : AlMaktryGunay2026.remark_5_4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:05:24.668797+00:00
-- url     : https://prove2.me/theorems/88fa31a1-5f4e-5abb-a3f4-3d5729290591
-- title:
--   Remark 5.4: Ut_n ∪ Lt_n is not closed under addition (n ≥ 2)
-- statement:
--   For n ≥ 2, E12 is upper triangular and E21 is lower triangular, but E12 + E21 is neither upper nor lower triangular.
-- source:
--   A. A. A. Al-Maktry and G. Günay, Scalar polynomial functions of triangular matrices over finite fields, arXiv:2612.15468 (2026), Remark 5.4

import Definitions.hex_17.hex_0f.Def_AlMaktryGunay2026_Defs
import Mathlib

namespace AlMaktryGunay2026

open Polynomial

theorem remark_5_4 (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) (hn : 2 ≤ n) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    (Matrix.single i₀ i₁ (1 : R)).IsUpperTriangular ∧
    (Matrix.single i₁ i₀ (1 : R)).IsLowerTriangular ∧
    ¬ (Matrix.single i₀ i₁ (1 : R) + Matrix.single i₁ i₀ 1).IsUpperTriangular ∧
    ¬ (Matrix.single i₀ i₁ (1 : R) + Matrix.single i₁ i₀ 1).IsLowerTriangular := by
  sorry

end AlMaktryGunay2026
