-- Prove2me | Theorems.hex_61.hex_a5.Thm_IntMul_Kappa_DeferredReadout_first_projector_ranks_of_frozen_witnesses
-- name    : IntMul.Kappa.DeferredReadout.first_projector_ranks_of_frozen_witnesses
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T17:35:18.087185+00:00
-- url     : https://prove2.me/theorems/61a57761-1385-49df-842c-58745ee48663
-- title:
--   Ranks 507 and 509 for the first deferred-readout edges in both round-seven witnesses
-- statement:
--   For the target triple (0, 1, 2) in the two frozen round-seven witness schedules, the first two rational frame projectors are strictly nested. The induced auxiliary edges are idempotent, nested in chronological order, and have ranks 507 and 509 in dimension 529. False selects the plain witness at slots 11469 and 19939. True selects the staircase witness at slots 11591 and 20148.
-- source:
--   https://prove2.me/theorems/7399eb26-6075-55dc-b546-3f0e3fc85eb7

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace
import Mathlib.Data.Rat.Defs

open Matrix
open scoped Kronecker

theorem IntMul.Kappa.DeferredReadout.first_projector_ranks_of_frozen_witnesses (staircase : Bool) :
    let a : Fin 23 := if staircase then 18 else 10
    let b : Fin 23 := if staircase then 19 else 11
    let c : Fin 23 := if staircase then 20 else 12
    let p : Fin 23 := if staircase then 21 else 13
    let diff (i j : Fin 23) : ℚ := (if j = i then 1 else 0) - (if j = p then 1 else 0)
    let proj {r : ℕ} (basis : Matrix (Fin r) (Fin 23) ℚ)
        (inverse : Matrix (Fin r) (Fin r) ℚ) : Matrix (Fin 23) (Fin 23) ℚ :=
      basis.transpose * (inverse * Matrix.of (fun i j => basis i j - (∑ k, basis i k) / 9))
    let E := proj (fun (_ : Fin 1) j => diff c j) (fun _ _ => 1 / 2)
    let L := proj (fun (i : Fin 3) j => diff (![a, b, c] i) j)
      (fun i j => (if i = j then 1 else 0) - 1 / 4)
    let T := proj (fun (_ : Fin 1) j => if j ∈ Finset.univ.image (![0, 1, 2] : Fin 3 → Fin 23)
      then 1 else 0) (fun _ _ => 1 / 2)
    let readout (P : Matrix (Fin 23) (Fin 23) ℚ) :
        Matrix (Fin 23 × Fin 23) (Fin 23 × Fin 23) ℚ :=
      1 - (1 - P) ⊗ₖ T
    L * E = E ∧ E ≠ L ∧
      readout E * readout E = readout E ∧ readout L * readout L = readout L ∧
      readout L * readout E = readout E ∧ (readout E).rank = 507 ∧ (readout L).rank = 509 := by sorry
