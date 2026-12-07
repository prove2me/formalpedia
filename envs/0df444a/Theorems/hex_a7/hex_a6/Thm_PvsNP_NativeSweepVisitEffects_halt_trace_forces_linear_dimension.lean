-- Prove2me | Theorems.hex_a7.hex_a6.Thm_PvsNP_NativeSweepVisitEffects_halt_trace_forces_linear_dimension
-- name    : PvsNP.NativeSweepVisitEffects.halt_trace_forces_linear_dimension
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T14:05:40.413708+00:00
-- url     : https://prove2.me/theorems/a7a65163-1eed-54a9-a486-8aae89483738
-- title:
--   The native ripple sweep forces halt-readout dimension exponential in its counter width
-- statement:
--   Start the explicit native one-work-tape ripple counter at a marked zero word of width k. Encode the native halt flag as zero or one in any field. If a finite-dimensional homogeneous linear dynamical system realizes that flag along the single native trajectory from time zero through its first halt at time 2(k+1)2^k+1, prove its dimension is at least 2(k+1)2^k+2. The seed of the linear system and its behavior after this clock are arbitrary.
-- source:
--   Exact output clock of the fixed native ripple sweep (Prove2Me ccbdf774-1ab5-5543-a452-7652505d4047) and triangular Hankel rank of a delayed first observation.

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

open Function Turing.MultiTapeTM.Universal
set_option autoImplicit false

theorem PvsNP.NativeSweepVisitEffects.halt_trace_forces_linear_dimension {F V : Type} [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V]
    (input : List ℕ) (out k : ℕ) (z : ℤ) (left right : List (Option ℕ))
    (emitted : List ℕ) (op : Module.End F V) (read : V →ₗ[F] F) (seed : V) :
    let row := fun (state : ℕ) (readSymbol : Option ℕ) (writeSymbol : Option (Option ℕ))
      (movement : SignType) (next output : Option ℕ) =>
      ((⟨state, none, [readSymbol]⟩, ⟨.zero, [(writeSymbol, movement)], output, next⟩) : Key × Act)
    let machine : Desc := ⟨1, 3, [
      row 3 (some 2) none .pos (some 2) none,
      row 4 (some 2) none .zero none (some out),
      row 1 (some 0) none .pos (some 1) none,
      row 1 (some 1) none .pos (some 1) none,
      row 2 (some 0) (some (some 1)) .pos (some 1) none,
      row 2 (some 1) (some (some 0)) .pos (some 2) none,
      row 1 (some 3) none .neg (some 3) none,
      row 2 (some 3) none .neg (some 4) none,
      row 3 (some 0) none .neg (some 3) none,
      row 3 (some 1) none .neg (some 3) none,
      row 4 (some 0) none .neg (some 4) none,
      row 4 (some 1) none .neg (some 4) none]⟩
    let initial : SCfg := ⟨some 3, 0,
      [⟨z, left, some 2 :: List.replicate k (some 0) ++ some 3 :: right⟩]⟩
    let clock := 2 * (k + 1) * 2^k
    (∀ t ≤ clock+1, read ((op^t) seed) =
      if (((stepOut machine input)^[t]) (initial, emitted)).1.state.isNone then 1 else 0) →
    clock+2 ≤ Module.finrank F V := by
  sorry
