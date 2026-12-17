-- Prove2me | Theorems.hex_b6.hex_fc.Thm_Sublemma_MO_mo_401128
-- name    : Sublemma.MO.mo_401128
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:58.226039+00:00
-- url     : https://prove2.me/theorems/b6fc8ed4-14a4-528e-8a3b-5eb6af2edf69
-- title:
--   Is the (left or right) Bol property isotopy-invariant?
-- statement:
--   # Is the (left or right) Bol property isotopy-invariant?
--
--   Source: https://mathoverflow.net/questions/401128
--
--   Status: MathOverflow 401128 had no answers in the catalogue snapshot. `main` states the
--   affirmative answer: each of the two Bol identities, separately, is preserved by loop isotopies.
--
--   Question (saolof, MathOverflow 401128, 2021; CC BY-SA 4.0). It is well known that a loop
--   satisfies both the left Bol property `(x(yx))z = x(y(xz))` and the right Bol property
--   `((zx)y)x = z((xy)x)` if and only if it is a Moufang loop. It is also well known that the Moufang
--   property is preserved by loop isotopies. Are the left and right Bol identities preserved
--   individually by loop isotopies?
--
--   Formalization notes:
--   * A loop is a set with a binary operation `mul` and a two-sided identity `e` such that for all
--     `a, b` the equations `mul a x = b` and `mul y a = b` have unique solutions `x` and `y`.
--   * An isotopy from `(L, mul)` to `(M, mul')` is a triple of bijections `α β γ : L ≃ M` with
--     `γ (mul x y) = mul' (α x) (β y)` for all `x y`.
--   * "Preserved by loop isotopies" is read as: whenever a loop satisfying the identity is isotopic to
--     another loop, the other loop satisfies the identity too. `main` asserts this for the left Bol
--     identity and for the right Bol identity, each on its own.
-- source:
--   https://mathoverflow.net/questions/401128

import Mathlib
import Definitions.hex_14.hex_51.Def_Sublemma_Rem_mo_401128

set_option autoImplicit false

open Problem
universe u v

namespace Sublemma.MO
theorem mo_401128 :
    (∀ (L : Type u) (M : Type v) (mul : L → L → L) (e : L) (mul' : M → M → M) (e' : M)
      (α β γ : L ≃ M), IsLoop mul e → IsLoop mul' e' → IsIsotopy mul mul' α β γ →
      LeftBol mul → LeftBol mul') ∧
    (∀ (L : Type u) (M : Type v) (mul : L → L → L) (e : L) (mul' : M → M → M) (e' : M)
      (α β γ : L ≃ M), IsLoop mul e → IsLoop mul' e' → IsIsotopy mul mul' α β γ →
      RightBol mul → RightBol mul') := by sorry
end Sublemma.MO
