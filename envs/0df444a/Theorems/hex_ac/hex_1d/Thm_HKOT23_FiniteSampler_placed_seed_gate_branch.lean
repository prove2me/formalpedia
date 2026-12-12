-- Prove2me | Theorems.hex_ac.hex_1d.Thm_HKOT23_FiniteSampler_placed_seed_gate_branch
-- name    : HKOT23.FiniteSampler.placed_seed_gate_branch
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-12T17:25:08.671725+00:00
-- url     : https://prove2.me/theorems/ac1d30e1-c7f7-5ee0-ba0c-e30504813de6
-- title:
--   Clean conditional action on the physical sample wires
-- statement:
--   A controlled gate acting on selected data wires is enabled by one seed code. On clean input the seed is preserved and all temporary bits are reset.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

open Matrix QAlgorithms QuantumLTF.Membership
open Thm49Primitives Thm410Router

open Classical in
theorem HKOT23.FiniteSampler.placed_seed_gate_branch {h q s b K : ℕ} (loc : Fin h ↪ Fin s) (target : Fin q ↪ Fin b)
    (pat : Qubits h) (A : Matrix (Qubits q) (Qubits q) ℂ)
    (G : Circuit gates12 (q+1)) (hSize : G.size ≤ K)
    (hG : ∀ x y, G.unitary x y =
      if x (Fin.last q) = y (Fin.last q) then
        if x (Fin.last q) then A (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
        else (1 : Matrix (Qubits q) (Qubits q) ℂ) (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
      else 0) :
    ∃ C : Circuit gates12 (s+b+(h+1)), C.size ≤ K+24*(h+1) ∧
      ∀ (r r' : Qubits s) (x y : Qubits b) (a : Qubits (h+1)),
        C.unitary (Fin.append (Fin.append r' y) a) (Fin.append (Fin.append r x) (fun _ => false)) =
          if r'=r ∧ a=(fun _ => false) then (if r ∘ loc=pat then embedOp A target else 1) y x else 0 := by sorry
