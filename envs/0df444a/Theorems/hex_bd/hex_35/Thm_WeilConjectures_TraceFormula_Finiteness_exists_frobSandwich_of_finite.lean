-- Prove2me | Theorems.hex_bd.hex_35.Thm_WeilConjectures_TraceFormula_Finiteness_exists_frobSandwich_of_finite
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_frobSandwich_of_finite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:00:12.046083+00:00
-- url     : https://prove2.me/theorems/bd3548cf-5633-57a4-93af-cb2bb444e35b
-- title:
--   A purely inseparable finite map sits between two Frobenius powers
-- statement:
--   Let $\beta:C\to D$ be finite and injective, $D$ of prime characteristic $q$, with some $q^n$-th power of each element of $D$ in the image. There are $N$ and $\varphi:D\to C$ with $\varphi\circ\beta=(\cdot)^{q^N}$ and $\beta\circ\varphi=(\cdot)^{q^N}$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {C D : Type u} [CommRing C] [CommRing D]

theorem WeilConjectures.TraceFormula.Finiteness.exists_frobSandwich_of_finite (β : C →+* D) (hf : β.Finite)
    (hinj : Function.Injective β) (q : ℕ) [Fact q.Prime] [CharP D q]
    (hpow : ∀ d : D, ∃ n : ℕ, d ^ (q ^ n) ∈ Set.range β) :
    ∃ (N : ℕ) (φ : D →+* C), (∀ c, φ (β c) = c ^ q ^ N) ∧ ∀ d, β (φ d) = d ^ q ^ N := by sorry
