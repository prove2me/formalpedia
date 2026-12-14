-- Prove2me | Theorems.hex_96.hex_a4.Thm_POLY_holdsOnSubprogressions_of_forall
-- name    : POLY.holdsOnSubprogressions_of_forall
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T21:10:33.442478+00:00
-- url     : https://prove2.me/theorems/96a49e30-bbb9-5037-87bb-4191ac977d11
-- title:
--   Progression pullbacks give a property on subprogressions
-- statement:
--   For a property P of integer r-tuples, assume that for every positive modulus a and residue vector b the pullback t↦P(b+at) holds on an arithmetic progression. Then P holds on subprogressions of every arithmetic progression.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/POLY/Irreducibility/HilbertProgression.lean#L97-L113

import Mathlib.Data.Finset.Insert
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination
import Definitions.hex_a7.hex_56.Def_FourCubesMinimum_POLY_Irreducibility_HilbertProgression

set_option autoImplicit false

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
-/



/-!
# Properties of integer points holding on arithmetic progressions

A property `P` of points of `ℤ^r` *holds on a progression* if it holds at every `t ≡ b (mod a)`
for some `a ≥ 1` and `b ∈ ℤ^r`, and *holds on subprogressions* if every arithmetic progression
contains one on which it holds. The second notion is stable under finite conjunctions, which is
how the conditions in Hilbert's irreducibility theorem are combined.

## Main definitions

* `POLY.HoldsOnProgression P`: `P` holds on an arithmetic progression.
* `POLY.HoldsOnSubprogressions P`: every arithmetic progression contains one on which `P` holds.

## Main results

* `POLY.holdsOnSubprogressions_forall_mem`: finitely many properties holding on
  subprogressions hold together on subprogressions.
* `POLY.holdsOnSubprogressions_of_forall`: a property whose pullbacks along all affine maps
  `t ↦ b + a t` hold on progressions holds on subprogressions.
-/


namespace POLY

section Progression

variable {r : ℕ}















/-- If, for every progression `b + a ℤ^r`, the property `P` pulled back along `t ↦ b + a t`
holds on a progression, then `P` holds on a subprogression of every progression. -/
theorem holdsOnSubprogressions_of_forall {P : (Fin r → ℤ) → Prop}
    (hP : ∀ a : ℕ, 1 ≤ a → ∀ b : Fin r → ℤ,
      HoldsOnProgression fun t ↦ P fun i ↦ b i + a * t i) :
    HoldsOnSubprogressions P := by sorry

end Progression

end POLY
