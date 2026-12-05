-- Prove2me | Theorems.hex_8a.hex_7c.Thm_WeilConjectures_TraceFormula_Finiteness_exists_frobSandwich
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_frobSandwich
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:29:17.032909+00:00
-- url     : https://prove2.me/theorems/8a7ce66f-1a00-5d3a-8621-156152eecfd2
-- title:
--   A finite radicial extension sits between two Frobenius powers
-- statement:
--   For a finite radicial extension $R\to B$ of exponent $q=$ the exponential characteristic of $R$, there are $N$ and $\varphi:B\to R$ with $\varphi(r)=r^{q^N}$ on $R$ and $\varphi(b)=b^{q^N}$ in $B$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fa.hex_67.Def_WeilConjectures_TraceFormula_FinitenessStratMain

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {R B : Type} [CommRing R] [IsDomain R] [CommRing B] [Algebra R B]

theorem WeilConjectures.TraceFormula.Finiteness.exists_frobSandwich (hE : IsFiniteRadicialExt R B (ringExpChar R)) :
    ∃ (N : ℕ) (φ : B →+* R), (∀ r, φ (algebraMap R B r) = r ^ ringExpChar R ^ N) ∧
      ∀ b, algebraMap R B (φ b) = b ^ ringExpChar R ^ N := by sorry
