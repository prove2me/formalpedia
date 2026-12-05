-- Prove2me | Theorems.hex_49.hex_37.Thm_WeilConjectures_PoincareDuality_AcycLocal_tHens_baseChange_spec
-- name    : WeilConjectures.PoincareDuality.AcycLocal.tHens_baseChange_spec
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:39.764787+00:00
-- url     : https://prove2.me/theorems/493782c7-9ff3-5498-abc7-d6dad2e49342
-- title:
--   Henselization along (I, X) and finite base change, on spectra
-- statement:
--   For a finite $A$-algebra $A'$, the spectrum of the henselization of $A'[X]$ along $(IA',X)$ is the base change of that of `THens A I`.
-- source:
--   SGA 4, tome 3 (re-edition), Exposé XV (M. Artin), Notation 2.3 and Corollaire 2.4, p. 127 (PDF p. 134): A{t}, the henselization of A[t] at (rad A, t), and A'{t} ≅ A' ⊗_A A{t} for A' finite over A. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.AcycLocal
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open WeilConjectures.Etale.Henselization WeilConjectures.Etale
variable (A : Type) [CommRing A] (I : Ideal A)
open WeilConjectures.Etale.Henselization

theorem WeilConjectures.PoincareDuality.AcycLocal.tHens_baseChange_spec (A' : Type) [CommRing A'] [Algebra A A'] [Module.Finite A A'] :
    letI := (tBase A I).toAlgebra
    ∃ e : THens A I ⊗[A] A' ≃+* THens A' (I.map (algebraMap A A')),
      ∀ a : A', e (1 ⊗ₜ a) = tBase A' (I.map (algebraMap A A')) a := by sorry
