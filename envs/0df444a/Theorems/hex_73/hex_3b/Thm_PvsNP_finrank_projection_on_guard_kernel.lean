-- Prove2me | Theorems.hex_73.hex_3b.Thm_PvsNP_finrank_projection_on_guard_kernel
-- name    : PvsNP.finrank_projection_on_guard_kernel
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T22:58:17.060698+00:00
-- url     : https://prove2.me/theorems/733bbb71-4c4a-4ced-be27-e513a989d082
-- title:
--   A linear guard loses at most its output dimension in projection rank
-- statement:
--   Let a linear projection from a finite-dimensional space be surjective and let a second linear map impose guards. The dimension of the projection image of the guard kernel is at least the dimension of the projection target minus the dimension of the guard output space.
-- source:
--   Original rank accounting lemma for aligned multi-seed window replay.

import Lean.Elab.Tactic.Omega
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false

theorem PvsNP.finrank_projection_on_guard_kernel {K A B C : Type*} [Field K]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    (projection : A →ₗ[K] B) (guard : A →ₗ[K] C)
    (onto : Function.Surjective projection) :
    Module.finrank K B ≤
      Module.finrank K (projection.comp guard.ker.subtype).range + Module.finrank K C := by sorry
