-- Prove2me | Theorems.hex_6b.hex_49.Thm_HarrowNielsenRobust_separable_iff_extension_sp
-- name    : HarrowNielsenRobust.separable_iff_extension_sp
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:17.19907+00:00
-- url     : https://prove2.me/theorems/6b49045a-4086-5206-873e-210f589909f7
-- title:
--   Separable iff $\mathcal E\otimes\mathcal I_{A'B'}$ is separability-preserving (p. 7)
-- statement:
--   A gate $\mathcal E_{AB}$ is separable with respect to $A:B$ if and only if $\mathcal E_{AB}\otimes\mathcal I_{A'B'}$ is separability-preserving with respect to $AA':BB'$: if $\mathcal E$ is separable, $\mathcal E\otimes\mathcal I_{A'B'}$ is separability-preserving for all finite-dimensional ancillas $A'$, $B'$; conversely, if it is separability-preserving for ancillas $A'\cong A$, $B'\cong B$, then $\mathcal E$ is separable.
--
--   Differences from the source:
--   - reading: ancillas A', B' of unspecified dimension → "⇒" for all finite ancillas A', B' (index types in Type); "⇐" from ancillas A' ≅ A, B' ≅ B; reason: "⇐" needs ancillas at least as large as A, B (ρ(E) is prepared from |α⟩|β⟩ on AA' : BB'); stating "⇒" for every ancilla and "⇐" for the smallest sufficient one implies the iff under either reading
--   - reading: E_AB a quantum operation → E a trace-preserving quantum operation; reason: SP is a class of gates (p. 7), so E ⊗ I is in SP only if E is trace-preserving
--   - encoding: systems A, B of dimensions d_A, d_B ≥ 1 (p. 2) → finite nonempty index types a, b with d_A = card a, d_B = card b; reason: every finite-dimensional system is ℂ^n for a finite basis; nonemptiness is the standing assumption d ≥ 1 (excludes only the degenerate zero-dimensional case)
-- source:
--   arXiv:quant-ph/0301108v1, Separable iff extension separability-preserving (p. 7), p. 7

import Mathlib
import Definitions.hex_de.hex_d9.Def_HarrowNielsenRobust_Basic

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- arXiv:quant-ph/0301108v1, p. 7: a gate `E_{AB}` is separable with respect to `A : B` if and only if
`E_{AB} ⊗ I_{A'B'}` is separability-preserving with respect to `AA' : BB'`. If `E` is separable,
`E ⊗ I_{A'B'}` is separability-preserving for all finite ancillas `A'`, `B'`; conversely, if it is
separability-preserving for ancillas `A' ≅ A`, `B' ≅ B`, then `E` is separable. -/
theorem separable_iff_extension_sp {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b]
    (E : MatrixMap (a × b) (a × b) ℂ) (hE : IsChannel E) :
    (IsSeparableOp E → ∀ (a' b' : Type) [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b'],
      IsSP (extendOp (a' := a') (b' := b') E)) ∧
    (IsSP (extendOp (a' := a) (b' := b) E) → IsSeparableOp E) := by sorry

end HarrowNielsenRobust
