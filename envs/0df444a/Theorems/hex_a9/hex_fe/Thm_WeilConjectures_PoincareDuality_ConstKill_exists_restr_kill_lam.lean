-- Prove2me | Theorems.hex_a9.hex_fe.Thm_WeilConjectures_PoincareDuality_ConstKill_exists_restr_kill_lam
-- name    : WeilConjectures.PoincareDuality.ConstKill.exists_restr_kill_lam
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T17:27:33.662649+00:00
-- url     : https://prove2.me/theorems/a9fe1cec-a5b2-595e-8792-620fdec4e748
-- title:
--   Ext¹ classes die on a finite étale cover
-- statement:
--   Every class in $\mathrm{Ext}^1_U(\Lambda_\nu,\mathbb Q_\ell/\mathbb Z_\ell)$ dies after restriction to some finite étale surjective $U'\to U$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4c.hex_39.Def_WeilConjectures_PoincareDuality_FiniteEtalePush

open WeilConjectures WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.ExtQ WeilConjectures.P1Proper.Torsor0A5G
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
set_option maxHeartbeats 400000

theorem WeilConjectures.PoincareDuality.ConstKill.exists_restr_kill_lam (ν : ℕ) {U : Scheme.{0}}
    (y : Ext (const U (Lam.{0} ℓ ν)) (qSh ℓ U) 1) :
    ∃ (U' : Scheme.{0}) (π : U' ⟶ U) (_ : AlgebraicGeometry.Etale π), IsFinite π ∧
      Surjective π ∧ y.mapExactFunctor (restr π) = 0 := by sorry
